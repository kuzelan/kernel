"""Local development observations only. Never infer proof results from process exits."""

from collections import Counter
from datetime import datetime
from pathlib import Path
import json
import math
import os
import re
import stat
import subprocess
import tempfile


KINDS = ('rehearsal', 'witness', 'mutation', 'restore', 'proof', 'replay')
FIELDS = ('agent_minutes', 'tokens', 'human_minutes', 'interventions',
          'proof_repairs', 'change_minutes', 'spec_findings', 'review_findings')


USAGE_FIELDS = ('input_tokens', 'cached_input_tokens', 'output_tokens', 'total_tokens')


def add_arguments(parser):
    parser.allow_abbrev = False
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--record', nargs='+', action='extend', metavar='NAME=N',
                        help='add nonnegative integer increments once per invocation for '
                             + ', '.join(FIELDS))
    source.add_argument('--usage', nargs='+', action='extend', type=Path, metavar='PATH',
                        help='read complete distinct local Codex session JSONL files in order '
                             '(one per worker), without saving usage')
    parser.add_argument('--since', metavar='UTC', help='include token events at or after this UTC timestamp')
    parser.add_argument('--until', metavar='UTC', help='exclude token events at or after this UTC timestamp')


def increments(items):
    values = {}
    for item in items:
        name, _, raw = item.partition('=')
        if name not in FIELDS or name in values or not re.fullmatch('[0-9]+', raw):
            raise ValueError('use each listed metric once with a nonnegative integer')
        values[name] = int(raw)
    return values


def record(root, folder, step, values):
    from dev import check_git

    check_git(root)
    relative = folder.relative_to(root).as_posix()
    tracked = subprocess.check_output(['git', 'ls-files', '-z', '--', relative], cwd=root,
                                      stderr=subprocess.DEVNULL)
    ignored = subprocess.run(['git', 'check-ignore', '-q', '--', relative + '/'], cwd=root,
                             stderr=subprocess.DEVNULL)
    if tracked or ignored.returncode:
        raise ValueError('metrics directory must be ignored and untracked')
    folder.parent.mkdir(mode=0o700, exist_ok=True)
    folder.mkdir(mode=0o700, exist_ok=True)
    info = folder.lstat()
    if info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError('metrics directory must be owner-private')
    with tempfile.NamedTemporaryFile('w', dir=folder, prefix=step + '-', suffix='.json',
                                     encoding='utf-8', delete=False) as stream:
        json.dump(dict(step=step, increments=values), stream)
        stream.write('\n')


def load(path, step):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise OSError
    data = json.loads(path.read_text(encoding='utf-8'))
    if not isinstance(data, dict) or data.get('step') != step:
        raise ValueError
    return data


def outcome(run, step, kind):
    try:
        if not stat.S_ISDIR(run.lstat().st_mode):
            return 'skipped', None
        data = load(run / 'trial.json', step)
        if data['kind'] != kind:
            raise ValueError
        if data['state'] in ('preparing', 'launching'):
            return 'incomplete', None
        start, end = data['started'], data['finished']
        if not all(type(t) in (float, int) and math.isfinite(t) and t >= 0 for t in (start, end)):
            raise ValueError
        if end < start:
            raise ValueError
        if data['state'] == 'harness_error':
            return 'harness_error', end - start
        if data['state'] != 'finished' or type(data['exit_code']) is not int:
            raise ValueError
        return ('nonzero' if data['exit_code'] else 'zero'), end - start
    except FileNotFoundError:
        return 'incomplete', None
    except OSError:
        return 'skipped', None
    except (KeyError, ValueError, OverflowError, RecursionError):
        return 'malformed', None


def utc_time(raw):
    if not isinstance(raw, str) or not re.fullmatch(
            r'[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?(?:Z|\+00:00)', raw):
        raise ValueError('expected UTC timestamp with seconds')
    try:
        fmt = '%Y-%m-%dT%H:%M:%S.%f%z' if '.' in raw else '%Y-%m-%dT%H:%M:%S%z'
        return datetime.strptime(raw, fmt)
    except ValueError:
        raise ValueError('invalid UTC timestamp') from None


def token_counts(info):
    raw = info['total_token_usage']
    counts = {key: raw[key] for key in USAGE_FIELDS}
    if any(type(value) is not int or value < 0 for value in counts.values()):
        raise ValueError('invalid token counts')
    counts['uncached_input_tokens'] = counts['input_tokens'] - counts['cached_input_tokens']
    if counts['uncached_input_tokens'] < 0 or counts['total_tokens'] != (
            counts['input_tokens'] + counts['output_tokens']):
        raise ValueError('inconsistent token counts')
    return counts


def session_usage(path, since, until):
    """Subtract the last sample before the window from the last sample inside it."""
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError('expected a regular file')
    with path.open(encoding='utf-8') as stream:
        header = json.loads(stream.readline())
        if header['type'] != 'session_meta':
            raise ValueError('missing opening session metadata')
        session = header['payload']['id']
        started = utc_time(header['payload']['timestamp'])
        if not isinstance(session, str) or not session:
            raise ValueError('invalid session metadata')
        previous_time = started
        previous = baseline = selected = None
        for line in stream:
            row = json.loads(line)
            if row['type'] == 'session_meta' and row['payload']['id'] != session:
                raise ValueError('mixed sessions')
            if row['type'] != 'event_msg' or row['payload']['type'] != 'token_count':
                continue
            info = row['payload']['info']
            if info is None:  # Codex can emit rate-limit updates without a usage sample.
                continue
            stamp = utc_time(row['timestamp'])
            if stamp < previous_time:
                raise ValueError('out-of-order token event')
            previous_time = stamp
            counts = token_counts(info)
            if previous is not None and any(counts[k] < previous[k] for k in counts):
                raise ValueError('decreasing cumulative counters')
            previous = counts
            if until is not None and stamp >= until:
                continue
            if since is not None and stamp < since:
                baseline = counts
            else:
                selected = counts
    if selected is None:
        return session, 'no measured token event in the window'
    if since is not None and started < since and baseline is None:
        return session, 'no preceding token sample for the window'
    return session, {k: v - (baseline[k] if baseline else 0) for k, v in selected.items()}


def measured_usage(args):
    if not args.usage and (args.since is not None or args.until is not None):
        raise ValueError('UTC bounds require --usage')
    since = None if args.since is None else utc_time(args.since)
    until = None if args.until is None else utc_time(args.until)
    if since is not None and until is not None and since >= until:
        raise ValueError('--since must precede --until')
    seen = set()
    workers = []
    for number, path in enumerate(args.usage or (), 1):
        try:
            session, usage = session_usage(path, since, until)
        except (OSError, UnicodeError, json.JSONDecodeError, KeyError, TypeError, RecursionError):
            raise ValueError(f'usage unknown for worker {number}: unreadable or malformed session') from None
        except ValueError as exc:
            raise ValueError(f'usage unknown for worker {number}: {exc}') from None
        if session in seen:
            raise ValueError(f'duplicate session for worker {number}')
        seen.add(session)
        workers.append(usage)
    return workers


def report(root, args):
    workers = measured_usage(args)
    step = args.step
    archive = root / '.evidence'
    folder = archive / 'metrics'
    if archive.is_symlink() or folder.is_symlink():
        raise ValueError('unsafe metrics directory')
    if args.record:
        try:
            record(root, folder, step, increments(args.record))
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError('cannot confirm recording, check local totals before retrying') from exc

    print(f'{step} local process observations. Nonzero exits may be deliberate. '
          'No semantic or acceptance checks.')
    counts, seconds = Counter(), Counter()
    for run in archive.glob(f'{step}-*-*'):
        kind = run.name.split('-', 2)[1]
        if kind not in KINDS:
            continue
        status, duration = outcome(run, step, kind)
        counts[kind, status] += 1
        if duration is not None:
            seconds[kind, status] += duration
    if not counts:
        print('No local trials found.')
    for kind, status in sorted(counts):
        total = seconds.get((kind, status))
        elapsed = 'unknown' if total is None else f'{total:.3f}'
        print(f'{kind} {status} count={counts[kind, status]} total_seconds={elapsed}')

    totals = Counter()
    skipped = 0
    for path in folder.glob(f'{step}-*.json'):
        try:
            values = load(path, step)['increments']
            if not isinstance(values, dict) or not values or any(
                    k not in FIELDS or type(v) is not int or v < 0 for k, v in values.items()):
                raise ValueError
            totals.update(values)
        except (OSError, KeyError, ValueError, RecursionError):
            skipped += 1
    print(f'Manual totals from recorded increments only (skipped={skipped})')
    for name in FIELDS:
        print(f"{name}={totals.get(name, 'unknown')}")
    if workers:
        print('Measured Codex usage covers only token events in the selected sessions and window. '
              'Manual totals are separate.')
        combined = Counter()
        complete = True
        for number, usage in enumerate(workers, 1):
            if isinstance(usage, str):
                print(f'worker={number} usage=unknown reason={usage}')
                complete = False
            else:
                combined.update(usage)
                print(f'worker={number}', *(f'{k}={v}' for k, v in usage.items()))
        if not complete:
            print('selected_total=unknown')
            return 1
        print('selected_total', *(f'{k}={v}' for k, v in combined.items()))
    return 0
