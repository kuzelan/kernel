"""Read-only inventory comparison against one independently pinned local record."""

import hashlib
import json
import math
import re

from dev import affected, check_inputs, digest, input_path, require, snapshot
from dev_metrics import KINDS


def candidate(inputs):
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def pin(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value)


def unique_object(pairs):
    data = dict(pairs)
    require(len(data) == len(pairs), 'duplicate JSON key')
    return data


def regular(path):
    require(not any(parent.is_symlink() for parent in reversed(path.parents)) and not path.is_symlink(),
            'expected regular evidence file without symlinks. Use the physical parent directory '
            'and a regular file at the literal filename')
    require(path.is_file(), 'expected regular evidence file')


def trial_result(path, data, step):
    fields = set('step kind state argv started finished python exit_code inputs log_sha256'.split())
    require(data.keys() == fields and data['step'] == step and data['kind'] in KINDS and
            data['state'] == 'finished' and type(data['exit_code']) is int and
            isinstance(data['argv'], list) and data['argv'] and all(isinstance(arg, str) for arg in data['argv'])
            and all(type(t) in (float, int) and math.isfinite(t) for t in (data['started'], data['finished']))
            and 0 <= data['started'] <= data['finished'], 'expected a finished trial for this step')
    log = path.with_name('output.log')
    regular(log)
    require(digest(log) == data['log_sha256'], 'trial log digest mismatch')
    return [f"Finished {data['kind']} exit {data['exit_code']}, log SHA-256 {data['log_sha256']}"]


def summary_results(data, step):
    """Read reported observations, without executing the verifier or following embedded paths."""
    from k03_verify import FROZEN, plan

    schema = data['schema']
    three = schema == 'k03-verification-v2'
    require(step == 'K0.3' and (three or schema == 'k03-verification-v1') and
            data['status'] == 'matched' and data['candidate_sha256'] == candidate(data['inputs']),
            'expected a matched K0.3 summary with consistent inputs')
    expected = plan(three)
    kinds = list(expected['trial_kinds'])
    fields = set('schema status base inputs candidate_sha256 frozen_requirement_sha256 cache '
                 'trials checks storage_roots change_through_restore_seconds'.split())
    if three or 'plan' in data:
        fields.update(('plan', 'trial_kinds', 'obligations'))
        require(data['plan'] == expected['plan'] and data['trial_kinds'] == kinds and
                data['obligations'] == expected['obligations'],
                'inconsistent verifier plan')
    require(data.keys() == fields and data['trials'].keys() == set(kinds) and
            data['frozen_requirement_sha256'] == FROZEN and 'evidence/K0.3.md' in data['inputs'] and
            data['checks'].keys() == {'pins', 'check', 'impact', 'metrics'} and
            all(type(c['exit_code']) is int and c['exit_code'] == 0 and pin(c['sha256'])
                for c in data['checks'].values()), 'incomplete or ambiguous summary')
    lines = [f"Prior {schema} reports matched (unverified)"]
    if three:
        lines.append('Proof includes witness, restore includes replay.')
    packet = data['trials']['proof']['packet_sha256']
    require(pin(packet), 'invalid packet digest')
    for kind in kinds:
        trial = data['trials'][kind]
        supervision = trial['supervision']
        require(re.fullmatch(rf'K0\.3-{kind}-[a-z0-9_]+', trial['run']) and
                trial['packet_sha256'] == packet and supervision['kind'] == kind and
                supervision['run'] == trial['run'] and type(supervision['wrapper_status']) is int and
                supervision['wrapper_status'] == trial['wrapper_status'], f'inconsistent {kind} identity')
        status = trial['child_status']
        tuples = trial['tuples']
        mutant = kind == 'mutation'
        word = '1303a002' if mutant else '9302a002'
        pair = '5, 42' if mutant else '42, 6'
        counts = (73, 107) if mutant else (95, 140)
        trigger = 44040979 if mutant else 44040851
        require(all(type(trial[k]) is int for k in ('child_status', 'wrapper_status', 'direct_closed',
                                                     'direct_reports', 'combined_closed')) and
                trial['wrapper_status'] == status == int(mutant) and
                pin(trial['record_sha256']) and pin(trial['transcript_sha256']) and
                trial['word'] == word and (trial['direct_closed'], trial['direct_reports']) == counts and
                trial['combined_closed'] == (191 if kind in ('proof', 'restore') else 0) and
                tuples == [f'Some (false, {pair}, 2147483652, 0)'] * 2 + [f'Some (4, 2147483648, {trigger}, 4)'],
                f'inconsistent {kind} result')
        lines.append(f"{kind} exit {status}, {trial['word']}, {tuples[0]} twice, {tuples[2]}, "
                     f"closed {trial['direct_closed']}/{trial['direct_reports']} direct, "
                     f"{trial['combined_closed']} combined")
    return lines


def read_prior(path, expected, step):
    regular(path)
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected, 'prior file SHA-256 mismatch')
    try:
        data = json.loads(raw, object_pairs_hook=unique_object)
        inputs = data['inputs']
        check_inputs(inputs)
        for name, item in inputs.items():
            input_path(name)
            require(isinstance(item, list) and len(item) == 2 and pin(item[0]) and
                    type(item[1]) is int and 0 <= item[1] <= 0o777, 'invalid prior input')
        if path.name == 'trial.json':
            return inputs, trial_result(path, data, step)
        require(path.name == 'summary.json', 'expected trial.json or summary.json')
        return inputs, summary_results(data, step)
    except (KeyError, TypeError, AttributeError, OverflowError, RecursionError) as exc:
        raise ValueError('malformed or incomplete prior record') from exc


def decision_append(path, prior_hash):
    """Only the exact old file followed by extra lines in the final decision section."""
    from k03_verify import FROZEN

    lines = path.read_bytes().splitlines(keepends=True)
    if hashlib.sha256(b''.join(lines[4:66])).hexdigest() != FROZEN:
        return False
    header = b'## Maintainer decision\n'
    if lines.count(header) != 1 or lines.index(header) < 66:
        return False
    start = lines.index(header) + 1
    if any(line.lstrip().startswith(b'#') for line in lines[start:]):
        return False
    prefix = hashlib.sha256(b''.join(lines[:start]))
    for line in lines[start:-1]:
        prefix.update(line)
        if prefix.hexdigest() == prior_hash:
            return True
    return False


def compare(root, steps, args):
    prior, results = read_prior(args.prior, args.sha256, args.step)
    try:
        current = snapshot(root)
    except (OSError, ValueError) as exc:
        raise ValueError(f'{exc}. Resolve the input inventory and replay affected results.') from exc
    changes = []
    reporting = True
    for name in sorted(prior.keys() | current.keys()):
        if prior.get(name) == current.get(name):
            continue
        if name not in prior:
            change = 'added'
        elif name not in current:
            change = 'removed or excluded'
        elif prior[name][1] != current[name][1]:
            change = f'mode {prior[name][1]:04o} to {current[name][1]:04o}'
            if prior[name][0] != current[name][0]:
                change += ' and content'
        else:
            change = 'content'
        changes.append(f'{change} {name!r}')
        if change != 'content' or not (
                name == 'README.md' or
                (args.step == 'K0.3' and name == 'evidence/K0.3.md' and
                 decision_append(root / name, prior[name][0]))):
            reporting = False

    print(f'{args.step} prior {str(args.prior)!r} SHA-256 {args.sha256}')
    print(*results, sep='\n')
    print(f'Prior inputs ({len(prior)}) SHA-256 {candidate(prior)}')
    print(f'Current inputs ({len(current)}) SHA-256 {candidate(current)}')
    print(f'./dev impact {args.step} lists {len(affected(steps, args.step))} rows including this step.')
    if changes:
        print(*changes, sep='\n')
    if reporting:
        print('Possible reporting-only change.' if changes else 'Unchanged trial inputs.')
        print('Review the full diff, both input digests, toolchain, environment and prior independent reproduction. '
              'Replay affected results if in doubt.')
    else:
        print('Replay required. Review the full diff and recheck affected results during development. '
              'The independent reviewer runs the full check once on the frozen candidate.')
    print('The maintainer reviews the evidence and runs the checks manually before PR merge. '
          'Count a full check included in a verifier once per person.')
    print('Inventory comparison only. Check exclusions and semantics independently. No acceptance or reuse.')
