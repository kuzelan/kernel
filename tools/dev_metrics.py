"""Local development observations only. Never infer proof results from process exits."""

from collections import Counter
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


def add_arguments(parser):
    parser.allow_abbrev = False
    parser.add_argument('--record', nargs='+', action='extend', metavar='NAME=N',
                        help='add nonnegative integer increments once per invocation for '
                             + ', '.join(FIELDS))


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


def report(root, args):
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
    return 0
