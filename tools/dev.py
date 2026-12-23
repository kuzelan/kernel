"""Local planning and experiment support. This tool never accepts a proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
FINAL = "K7.11"


class Step(NamedTuple):
    path: str
    needs: tuple
    implement: str
    prove: str
    control: str


def require(condition, message):
    if not condition:
        raise ValueError(message)


def closure(edges, seeds):
    pending, seen = list(seeds), set()
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(edges[key])
    return seen


def plan(root):
    """Read the single source of step definitions, checking structure, not meaning."""
    overview = (root / 'ROADMAP.md').read_text(encoding='utf-8')
    stages = re.findall(r'^\| \[K(\d) [^\]]+\]\((docs/steps/[\w.-]+\.md)\) \| (\d+) \|', overview, re.M)
    require([s[0] for s in stages] == list('01234567'), 'expected K0 through K7 in order')
    paths = {f.relative_to(root).as_posix() for f in (root / 'docs/steps').glob('*.md')}
    require(len(paths) == len(stages) and paths == {s[1] for s in stages}, 'stage file mismatch')
    steps = {}
    for stage, name, count in stages:
        n = 0
        for line in (root / name).read_text(encoding='utf-8').splitlines():
            if not re.match(r'^\s*\|\s*K\d', line):
                continue
            cols = [c.strip() for c in line.strip().split('|')]
            require(len(cols) == 7 and not cols[0] and not cols[-1] and all(cols[1:6]),
                    f'{name} requires ID, Needs, Implement, Prove and Control')
            key, dep, build, proof, control = cols[1:6]
            n += 1
            require(key == f'K{stage}.{n}', f'{name} unexpected step {key}')
            needs = () if dep == '—' else tuple(dep.split(', '))
            require((key == 'K0.1') == (not needs), f'{key} unexpected root or dependency')
            require(len(set(needs)) == len(needs), f'{key} repeated dependency')
            steps[key] = Step(name, needs, build, proof, control)
        require(0 < n == int(count), f'{name} count differs from roadmap')
    headline = re.findall(r'^\*\*(\d+) planned increments\b', overview, re.M)
    require(headline == [str(len(steps))], 'headline count differs from steps')
    graph = {k: row.needs for k, row in steps.items()}
    seen = set()
    for key in steps:
        stack = set()

        def visit(node):
            require(node in graph, f'unknown dependency {node}')
            require(node not in stack, f'cycle at {node}')
            if node not in seen:
                stack.add(node)
                for parent in graph[node]:
                    visit(parent)
                stack.remove(node)
                seen.add(node)

        visit(key)
    require(FINAL in steps and closure(graph, [FINAL]) == set(steps), 'incomplete release closure')
    gates(steps)
    return steps


def gates(steps):
    out = {}
    for key, row in steps.items():
        if key.startswith('K7.'):
            for m in re.findall(r'\*\*(M5\.\d+)\*\*', row.implement):
                out.setdefault(m, []).append(key)
    require(set(out) == {f'M5.{n}' for n in range(1, 6)}, 'missing or unknown M5 gate')
    return out


def ids(steps, subset):
    return ', '.join(k for k in steps if k in subset) or 'none'


def impact(steps, key):
    reverse = {k: [] for k in steps}
    for k, step in steps.items():
        for dep in step.needs:
            reverse[dep].append(k)
    return ids(steps, closure(reverse, [key]))


def packet(steps, key):
    row = steps[key]
    return f"""# {key} · Open work packet

Source — {row.path}
Direct prerequisites to verify — {ids(steps, row.needs)}

## Fixed requirement

- Implement — {row.implement}
- Prove — {row.prove}
- Control — {row.control}

## Complete before changing behaviour

- Input revision, permitted paths and applicable prerequisite evidence
- Exact theorem, layer, public observations, quantifiers and trusted assumptions
- Constructive witness, independent oracle and predicted semantic failure
- Specification challenge, counterexample and agreed disposition

## Complete before requesting acceptance

- Changed files, tool pins, exact inputs and commands
- Theorem names, checked count, complete axiom report and remaining gaps
- Witness, mutation, observed rejection, restoration and fresh replay references
- Affected results and replay decisions
- Independent reproduction, unresolved findings and next action

Review scope including this step — {impact(steps, key)}

This packet does not establish acceptance. See docs/proofs.md.
"""


def snapshot(root, dest):
    overrides = {'GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE', 'GIT_COMMON_DIR',
                 'GIT_OBJECT_DIRECTORY'}
    require(not overrides.intersection(os.environ), 'unset Git repository overrides')
    top = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], cwd=root)
    require(Path(os.fsdecode(top.rstrip(b'\n'))).resolve() == root, 'wrong Git root')
    require(root not in dest.parents, 'use a temporary directory outside the checkout')
    names = subprocess.check_output(
        ['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard'], cwd=root)
    manifest = {}
    for raw in sorted(set(names.split(b'\0')) - {b''}):
        name = os.fsdecode(raw)
        rel = Path(name)
        require(not rel.is_absolute() and '..' not in rel.parts and
                rel.parts[0] not in ('.git', '.evidence'), f'unsupported path {name}')
        src, dst = root / rel, dest / rel
        require(src.resolve() == src and src.is_file(), f'expected regular input {name}')
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(src, dst)
        manifest[name] = [digest(dst), dst.stat().st_mode & 0o777]
    require({'dev', 'tools/dev.py', 'tools/test_dev.py', 'ROADMAP.md'} <= manifest.keys(),
            'incomplete snapshot')
    return manifest


def save_record(run, record):
    partial = run / 'trial.json.tmp'
    partial.write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
    partial.replace(run / 'trial.json')


def digest(path):
    value = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(block)
    return value.hexdigest()


def trial(root, key, kind, command):
    require(command and command[0] == '--' and len(command) > 1, 'supply -- followed by a command')
    archive = root / '.evidence'
    require(not archive.is_symlink(), 'unsafe evidence directory')
    archive.mkdir(mode=0o700, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix=f'{key}-{kind}-', dir=archive))
    print(f'Local trial only. Inspect {run}', flush=True)
    record = dict(step=key, kind=kind, argv=command[1:], started=time.time(),
                  python=sys.version, state='preparing', exit_code=None)
    try:
        save_record(run, record)
        with tempfile.TemporaryDirectory(prefix='kuzelan-trial-') as tmp:
            work = Path(tmp).resolve()
            record['inputs'] = snapshot(root, work)
            steps = plan(work)
            require(key in steps, 'step missing from copied plan')
            (run / 'packet.md').write_text(packet(steps, key), encoding='utf-8')
            record.update(state='launching')
            save_record(run, record)
            with (run / 'output.log').open('xb') as log:
                status = subprocess.run(command[1:], cwd=work, stdin=subprocess.DEVNULL,
                                        stdout=log, stderr=subprocess.STDOUT).returncode
            record.update(exit_code=status, log_sha256=digest(run / 'output.log'))
        record.update(state='finished', finished=time.time())
        save_record(run, record)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        record.update(state='harness_error', error=str(exc), finished=time.time())
        save_record(run, record)
        print(f'Inconclusive trial — {exc}', file=sys.stderr)
        return 126
    print(f'Process exit {status}. Inspect the semantic outcome separately.')
    return status if 0 <= status <= 125 else 127


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest='action', required=True)
    for name in ('check', 'matrix'):
        cmds.add_parser(name)
    for name in ('packet', 'impact', 'trial'):
        sub = cmds.add_parser(name)
        sub.add_argument('step')
    sub.add_argument('kind', choices=('rehearsal', 'witness', 'mutation', 'restore', 'proof', 'replay'))
    argv = sys.argv[1:]
    split = argv.index('--') if argv[:1] == ['trial'] and '--' in argv else len(argv)
    args = parser.parse_args(argv[:split])
    steps = plan(ROOT)
    if hasattr(args, 'step'):
        require(args.step in steps, f'unknown step {args.step}')
    if args.action == 'check':
        print(f'{len(steps)} roadmap rows. Structural checks only. No theorem checked.', flush=True)
        return subprocess.run([sys.executable, '-I', '-B', 'tools/test_dev.py'], cwd=ROOT).returncode
    if args.action == 'matrix':
        graph = {k: s.needs for k, s in steps.items()}
        for name, keys in sorted(gates(steps).items()):
            print(f'{name} direct gates — {ids(steps, keys)}')
            print(f'  Including prerequisites — {ids(steps, closure(graph, keys))}')
        print(f'Whole release — {ids(steps, closure(graph, [FINAL]))}')
    elif args.action == 'impact':
        print(impact(steps, args.step))
    elif args.action == 'packet':
        print(packet(steps, args.step), end='')
    else:
        return trial(ROOT, args.step, args.kind, argv[split:])
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f'Cannot complete check — {exc}', file=sys.stderr)
        sys.exit(126 if sys.argv[1:2] == ['trial'] else 1)
