"""Replay the accepted K0.1 finite model. Only Lean checks the theorems."""

import hashlib
import json
import os
from pathlib import Path
import sys
import time

DEFAULT_LEAN = '.cache/lean-4.24.0-darwin_aarch64/bin/lean'
LEAN_SHA256 = '9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437'
VERSION = ('Lean (version 4.24.0, arm64-apple-darwin23.6.0, '
           'commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)')
PINS = {
    'proof/k01/Authority.lean': '350b2e531dc70f53397f2c932bea798ea8791bbc315049c73ae4b84b666201de',
    'tools/k01.py': 'f27a3d34d3bd0f538c43741e9ff6cc355ebc90e8cbc1c1ff1b582a2aac70eb52',
    'docs/contract.md': 'f4102bbc57ab0956a9151073427eeb7b37baa70807e1c27bf8f9468106367c30',
    'evidence/K0.1.md': '4ea6c7cec2f9ffe9c40dd4bf67bfa4b2fd14acd5cdff4177d163b41ea02ddb8b',
}

# Fixed expectations from the contract and accepted record, independent of the driver.
ALLOWS = (
    'K01.Role.A, K01.Op.Write, K01.Object.Data (K01.Role.A)',
    'K01.Role.B, K01.Op.Write, K01.Object.Data (K01.Role.B)',
    'K01.Role.S, K01.Op.Read, K01.Object.Store',
    'K01.Role.S, K01.Op.Read, K01.Object.Grants',
)
CONTROLS = {
    'write-store': ('A, Write, Store', 'A Write Store',
                    'K01.Role.A, K01.Op.Write, K01.Object.Store'),
    'read-peer': ('A, Read, Data B', 'A Read (Data B)',
                  'K01.Role.A, K01.Op.Read, K01.Object.Data (K01.Role.B)'),
    'execute-data': ('A, Execute, Data A', 'A Execute (Data A)',
                     'K01.Role.A, K01.Op.Execute, K01.Object.Data (K01.Role.A)'),
}
THEOREMS = ('authority_exact', 'write_confined', 'peer_denied', 'kernel_devices_denied',
            'a_write_data', 'b_write_data', 's_read_store', 's_read_grants', 'a_read_b_denied')


def expected_output(control):
    """Compare the entire pinned transcript. Even extra diagnostics invalidate a control."""
    lines = [VERSION]
    if control:
        rule, goal, _ = CONTROLS[control]
        lines.append(f"Adding to allowed after 'match r, op, o with': | {rule} => true")
    lines.extend(f'({query}) allowed=true policy=true' for query in ALLOWS)
    for name, (_, _, query) in CONTROLS.items():
        value = 'true' if name == control else 'false'
        lines.append(f'({query}) allowed={value} policy=false')
    report = 'does not depend on any axioms'
    if control:
        lines.extend(['Mutation.lean:64:12: error: Tactic `decide` proved that the proposition',
                      f'  allowed {goal} = true ↔ ({rule}) ∈ policy', 'is false'])
        report = 'depends on axioms: [sorryAx]'
    lines.extend(f"'K01.{name}' {report}" for name in THEOREMS)
    return ('\n'.join(lines) + '\n').encode('utf-8')


def check_lean(path):
    # This pins the executable only. Lean also loads libraries and bundled Init
    # from the separately trusted distribution described in evidence/K0.1.md.
    if not path.is_file() or not os.access(path, os.X_OK):
        raise ValueError(f'expected executable Lean 4.24.0 at {path} (or supply --lean PATH)')
    if hashlib.sha256(path.read_bytes()).hexdigest() != LEAN_SHA256:
        raise ValueError(f'Lean SHA-256 mismatch at {path}')


def verify(root, lean, trial):
    lean = (root / DEFAULT_LEAN if lean is None else Path(lean)).absolute()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(('LEAN_', 'ELAN_', 'DYLD_', 'LD_'))}
    manifest = None
    runs = set()

    def validate_inputs(inputs):
        nonlocal manifest
        if 'tools/verify_k01.py' not in inputs:
            raise ValueError('missing verifier in snapshot')
        for path, pin in PINS.items():
            if path not in inputs or inputs[path][0] != pin:
                raise ValueError(f'missing or changed K0.1 input {path}')
        if manifest is None:
            manifest = {path: entry.copy() for path, entry in inputs.items()}
        elif inputs != manifest:
            raise ValueError('input manifest differs from witness')
        check_lean(lean)

    def run(kind, control=None):
        argv = [sys.executable, '-I', '-B', 'tools/k01.py', str(lean)]
        if control:
            argv.append(control)
        print(f'K0.1 {kind} {control or ""}'.rstrip(), flush=True)
        code = 1 if control else 0
        try:
            start = time.time()
            status, directory = trial(root, 'K0.1', kind, ['--', *argv], timeout=60,
                                      env=env, validate_inputs=validate_inputs)
            end = time.time()
            if status != code:
                raise ValueError(f'expected wrapper status {code}, got {status}')
            if directory in runs or directory.parent != root / '.evidence':
                raise ValueError('expected a fresh local trial directory')
            runs.add(directory)
            record = json.loads((directory / 'trial.json').read_bytes())
            if not start <= record['started'] <= record['finished'] <= end:
                raise ValueError('stale or inconsistent trial times')
            expected = dict(step='K0.1', kind=kind, argv=argv, state='finished',
                            exit_code=code, python=sys.version, inputs=manifest)
            if manifest is None or type(record['exit_code']) is not int:
                raise ValueError('missing snapshot or invalid child status')
            for field, value in expected.items():
                if record[field] != value:
                    raise ValueError(f'unexpected trial {field}')
            log = (directory / 'output.log').read_bytes()
            if hashlib.sha256(log).hexdigest() != record['log_sha256']:
                raise ValueError('log SHA-256 mismatch')
            if log != expected_output(control):
                raise ValueError('unexpected Lean output, inspect output.log')
        except (OSError, ValueError, KeyError, TypeError) as exc:
            print(f'K0.1 {control or kind} failed ({exc})', file=sys.stderr)
            return False
        return True

    try:
        check_lean(lean)
    except (OSError, ValueError) as exc:
        print(f'Cannot replay K0.1 ({exc})', file=sys.stderr)
        return 1
    print(f'K0.1 controls include {", ".join(CONTROLS)}.', flush=True)
    if not run('witness') or not run('proof'):
        return 1
    for control in CONTROLS:
        rejected = run('mutation', control)
        restored = run('restore')
        if not rejected or not restored:
            return 1
    if not run('replay'):
        return 1
    print('K0.1 finite U-mode memory model replayed. Each of 6 clean runs matched '
          '7 examples and 9 named axiom-free theorem reports. All 3 mutations failed '
          'at the expected authority_exact case. Recovery reports are not proofs.')
    return 0
