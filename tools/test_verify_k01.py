"""Synthetic trials only. Never launch Lean or read a previous run."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_k01 as verifier


class VerifyK01(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.lean = self.root / verifier.DEFAULT_LEAN
        self.lean.parent.mkdir(parents=True)
        self.lean.write_bytes(b'fixture')
        self.lean.chmod(0o700)
        self.pin = hashlib.sha256(b'fixture').hexdigest()
        self.archive = self.root / '.evidence'
        self.archive.mkdir()
        self.inputs = {path: [pin, 0o644] for path, pin in verifier.PINS.items()}
        self.inputs['tools/verify_k01.py'] = ['1' * 64, 0o644]

    def replay(self, *, change='witness', log=None, fields=None, status=None,
               before=None, lean=None):
        self.launched = []

        def trial(root, key, kind, command, *, timeout, env, validate_inputs):
            self.assertEqual((root, key), (self.root, 'K0.1'))
            self.assertEqual(command[:6], ['--', sys.executable, '-I', '-B',
                                           'tools/k01.py', str(self.lean)])
            self.assertEqual(len(command), 7 if kind == 'mutation' else 6)
            self.assertTrue(0 < timeout <= 60)
            self.assertNotIn('LEAN_PATH', env)
            self.assertNotIn('LEAN_SYSROOT', env)
            control = command[6] if kind == 'mutation' else None
            label = control or kind
            run = Path(tempfile.mkdtemp(prefix=f'{key}-{kind}-', dir=self.archive))
            inputs = {path: entry.copy() for path, entry in self.inputs.items()}
            if label == change and before:
                before(inputs)
            validate_inputs(inputs)
            self.launched.append(label)
            code = 1 if control else 0
            output = log if label == change and log is not None else verifier.expected_output(control)
            record = dict(step=key, kind=kind, argv=command[1:], state='finished',
                          started=time.time(), finished=time.time(), python=sys.version,
                          inputs=inputs, exit_code=code, log_sha256=hashlib.sha256(output).hexdigest())
            if label == change:
                record.update(fields or {})
                if status is not None:
                    code = status
            (run / 'output.log').write_bytes(output)
            (run / 'trial.json').write_text(json.dumps(record), encoding='utf-8')
            return code, run

        with patch.object(verifier, 'LEAN_SHA256', self.pin), \
                patch.dict(os.environ, LEAN_PATH='other', LEAN_SYSROOT='other'), \
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            return verifier.verify(self.root, lean, trial)

    def test_fresh_sequence(self):
        self.assertEqual(self.replay(), 0)
        self.assertEqual(self.launched, ['witness', 'proof', 'write-store', 'restore',
                                         'read-peer', 'restore', 'execute-data', 'restore', 'replay'])
        self.assertEqual(len(list(self.archive.iterdir())), 9)

    def test_checker_before_launch(self):
        self.lean.write_bytes(b'wrong version')
        self.assertEqual(self.replay(lean=str(self.lean)), 1)
        self.assertFalse(self.launched)
        self.lean.unlink()
        self.assertEqual(self.replay(), 1)
        self.assertFalse(self.launched)

    def test_copied_pins_and_modes_before_launch(self):
        for path in ('proof/k01/Authority.lean', 'tools/k01.py',
                     'docs/contract.md', 'evidence/K0.1.md'):
            with self.subTest(path=path):
                self.assertEqual(self.replay(before=lambda m: m.update({path: ['0'*64, 0o644]})), 1)
                self.assertFalse(self.launched)
        self.assertEqual(self.replay(before=lambda m: m.pop('tools/verify_k01.py')), 1)
        self.assertFalse(self.launched)
        self.assertEqual(self.replay(before=lambda m: m.pop('tools/k01.py')), 1)
        self.assertFalse(self.launched)
        self.assertEqual(self.replay(change='proof',
                                     before=lambda m: m.update({'tools/verify_k01.py':
                                                                ['1' * 64, 0o755]})), 1)
        self.assertEqual(self.launched, ['witness'])

    def test_finished_record_bound_to_this_run(self):
        for fields in ({'state': 'launching'}, {'step': 'K0.2'}, {'kind': 'proof'},
                       {'started': 1}, {'finished': None}, {'argv': []}, {'inputs': {}},
                       {'log_sha256': '0'*64}, {'exit_code': 1}, {'exit_code': False}):
            with self.subTest(fields=fields):
                self.assertEqual(self.replay(fields=fields), 1)

    def test_clean_version_examples_and_theorems(self):
        clean = verifier.expected_output(None)
        lines = clean.splitlines(keepends=True)
        self.assertEqual((len(lines), clean.count(b' allowed='), clean.count(b'does not depend')),
                         (17, 7, 9))
        for log in (b'', clean.replace(b'4.24.0', b'4.23.0'), clean + lines[1],
                    clean.replace(lines[1], b''), clean.replace(lines[2], lines[1]),
                    clean.replace(b'allowed=false', b'allowed=true', 1),
                    clean.replace(b'authority_exact', b'other'), clean + lines[-1],
                    clean.replace(lines[-1], b''), b''.join(lines[:8]),
                    clean.replace(b'does not depend on any axioms', b'depends on axioms: [sorryAx]', 1)):
            with self.subTest(log=log):
                self.assertEqual(self.replay(log=log), 1)

    def test_wrong_rejections_still_restore(self):
        log = verifier.expected_output('write-store')
        for wrong in (b'syntax error', verifier.expected_output('read-peer'),
                      log.replace(b'allowed=true policy=false', b'allowed=false policy=false'),
                      log.replace(b'allowed=false policy=false', b'allowed=true policy=false', 1),
                      log.replace(b'allowed A Write Store', b'allowed A Read (Data B)'),
                      log.replace(b'Mutation.lean:64', b'Mutation.lean:69'),
                      log.replace(b'[sorryAx]', b'[sorryAx, propext]', 1),
                      log + b'unrelated error\n', log.replace(log.splitlines()[-1], b'')):
            with self.subTest(log=wrong):
                self.assertEqual(self.replay(change='write-store', log=wrong), 1)
                self.assertEqual(self.launched[-2:], ['write-store', 'restore'])

    def test_timeout_wrong_exit_and_broken_restore(self):
        for status in (0, 126, 127):
            self.assertEqual(self.replay(change='read-peer', status=status), 1)
            self.assertEqual(self.launched[-2:], ['read-peer', 'restore'])
        self.assertEqual(self.replay(change='execute-data', fields={'exit_code': 0}), 1)
        self.assertEqual(self.launched[-2:], ['execute-data', 'restore'])
        self.assertEqual(self.replay(change='restore', log=b''), 1)
        self.assertEqual(self.launched, ['witness', 'proof', 'write-store', 'restore'])
        self.assertEqual(self.replay(change='replay', status=126), 1)


if __name__ == '__main__':
    unittest.main()
