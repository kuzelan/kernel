"""Exercise the harness in disposable repositories. No proof assistant is run."""

from contextlib import redirect_stderr, redirect_stdout
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dev


class Harness(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
        self.env['GIT_CONFIG_GLOBAL'] = os.devnull
        self.env['PYTHONOPTIMIZE'] = '1'
        for f in ('dev', '.gitignore', 'ROADMAP.md'):
            shutil.copy(dev.ROOT / f, self.root)
        for d in ('tools', 'docs/steps'):
            shutil.copytree(dev.ROOT / d, self.root / d)
        self.first = self.root / 'docs/steps/00-foundation.md'
        self.base = self.first.read_text(encoding='utf-8')

    def cli(self, *args):
        return subprocess.run(['./dev', *args], cwd=self.root, env=self.env,
                              text=True, capture_output=True)

    def init_git(self):
        subprocess.run(['git', 'init', '-q'], cwd=self.root, env=self.env, check=True)

    def change(self, old, new):
        self.assertIn(old, self.base)
        self.first.write_text(self.base.replace(old, new, 1), encoding='utf-8')

    def test_check_selection(self):
        tools = self.root / 'tools'
        # A mistaken launch of the discovery driver must fail without recursion.
        passing = """import unittest
if __name__ == '__main__':
    raise SystemExit('unexpected discovery')
class Example(unittest.TestCase):
    def test_selected(self):
        pass
"""
        for name in ('test_dev', 'test_second'):
            (tools / f'{name}.py').write_text(passing, encoding='utf-8')
        (tools / 'test_excluded.py').write_text(
            "from pathlib import Path\nPath('imported').touch()\nraise AssertionError", encoding='utf-8')
        result = self.cli('check', '--structure')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('roadmap rows', result.stdout)
        self.change('| K0.2 | K0.1 |', '| K0.2 | K0.2 |')
        result = self.cli('check', '--structure')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('cycle at K0.2', result.stderr)
        result = self.cli('check', '--only', 'test_dev', 'test_second')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('Ran 2 tests', result.stderr)
        self.assertFalse((self.root / 'imported').exists())

        for source, reason in [('', 'no tests in test_second'),
                               ("raise ImportError('broken module')", 'broken module'),
                               ('raise SystemExit(0)', 'exited during loading'),
                               (passing.replace('pass', 'self.skipTest("skipped")'), 'skipped'),
                               (passing.replace('pass', 'self.fail("failed")'), 'failed')]:
            with self.subTest(reason=reason):
                (tools / 'test_second.py').write_text(source, encoding='utf-8')
                result = self.cli('check', '--only', 'test_dev', 'test_second')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stderr)

    def test_invalid_check_selection(self):
        (self.root / 'tools/test_dev.py').write_text(
            "from pathlib import Path\nPath('imported').touch()", encoding='utf-8')
        for names in [(), ('',), ('test_unknown',), ('dev',), ('tools/test_dev',),
                      ('test_dev.py',), ('test_dev', 'test_dev'), ('test_dev', 'test_unknown'),
                      ('test_dev', '--only', 'test_dev'), ('test_dev', '--structure')]:
            with self.subTest(names=names):
                result = self.cli('check', '--only', *names)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse((self.root / 'imported').exists())

    def test_packet_and_impact(self):
        steps = dev.plan(self.root)
        self.assertIn(steps['K0.1'].control, dev.packet(steps, 'K0.1'))
        self.assertEqual(self.cli('packet', 'K0.1').stdout, dev.packet(steps, 'K0.1'))
        self.assertEqual(dev.impact(steps, 'K0.1').split(', '), list(steps))
        self.assertEqual(dev.impact(steps, dev.FINAL), dev.FINAL)
        result = self.cli('packet', 'K99')
        self.assertEqual(result.returncode, 1)
        self.assertIn('unknown step K99', result.stderr)

    def check_packet_workflow(self, output):
        text = ' '.join(output.split())
        for rule in ('historical acceptance or a reviewed PR merged by the maintainer',
                     'Keep gaps open and dependent experiments provisional',
                     'unmerged earlier step of the same checkpoint is provisional',
                     'only affected checks',
                     'Full verification waits for the checkpoint',
                     'reviewer runs the full verification, '
                     'including `./dev check`, once on the final frozen inputs',
                     'exact claim proposed for acceptance, if any, from open or provisional work',
                     'exact commands with expected and observed results in the PR',
                     'maintainer reviews the PR and needs no manual rerun',
                     "maintainer's merge of the reviewed PR approves only the evidenced scope",
                     'No separate sign-off, status edit or extra run for merge or release'):
            self.assertEqual(text.count(rule), 1, rule)
        self.assertNotIn('requesting acceptance', text)

    def test_role_packets(self):
        self.init_git()
        plain = self.cli('packet', 'K0.2').stdout
        self.check_packet_workflow(plain)
        for role, action in [('spec-reviewer', 'Derive an independent oracle'),
                             ('implementer', 'Freeze the requirement'),
                             ('reviewer', 'Review the full diff, untracked files')]:
            with self.subTest(role=role):
                result = self.cli('packet', 'K0.2', '--role', role)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue(result.stdout.endswith(plain))
                for text in (action, str(self.root), 'unborn` (dirty)', 'evidence applies',
                             'evidence/K0.1.md (missing)', 'grants no permissions'):
                    self.assertIn(text, result.stdout)
                brief = self.cli('packet', 'K0.2', '--role', role, '--brief')
                self.assertEqual(brief.returncode, 0, brief.stderr)
                for output in (result.stdout, brief.stdout):
                    self.check_packet_workflow(output)
        (self.root / 'evidence').mkdir()
        (self.root / 'evidence/K0.1.md').write_text('private content', encoding='utf-8')
        result = self.cli('packet', 'K0.2', '--role', 'reviewer')
        self.assertIn('evidence/K0.1.md (present)', result.stdout)
        self.assertNotIn('private content', result.stdout)
        self.assertEqual(self.cli('packet', 'K0.2', '--role', 'maintainer').returncode, 2)
        self.assertFalse((self.root / '.evidence').exists())

    def test_git_root_diagnostics(self):
        self.env.update(LC_ALL='C', GIT_CEILING_DIRECTORIES=str(self.root.parent))
        for args, expected in [(('packet', 'K0.1', '--role', 'reviewer'), 1),
                               (('trial', 'K0.1', 'proof', '--', 'true'), 126)]:
            with self.subTest(args=args):
                result = self.cli(*args)
                self.assertEqual(result.returncode, expected, result.stderr)
                self.assertIn('not a git repository', result.stderr)

    def test_dispatch(self):
        for action in ('metrics', 'verify'):
            self.assertIn('unknown step', self.cli(action, 'K99').stderr)
        self.assertIn('only for K0.1', self.cli('verify', 'K0.2').stderr)
        (self.root / 'tools/verify_k01.py').write_text(
            'def verify(root, lean, trial):\n'
            '    print(root, lean, trial.__name__)\n'
            '    return 5\n', encoding='utf-8')
        for args, expected in [((), 'None'), (('--lean', 'my tool'), 'my tool')]:
            result = self.cli('verify', 'K0.1', *args)
            self.assertEqual(result.returncode, 5, result.stderr)
            self.assertEqual(result.stdout.strip(), f'{self.root} {expected} trial')

    def test_shape(self):
        for bad, reason in (('| K0.1 | K0.1 |', 'unexpected step'),
                            ('| K0.2 |  |', 'requires ID, Needs'),
                            ('| K0.2 | — |', 'unexpected root'),
                            ('| K0.2 | K0.1, K0.1 |', 'repeated dependency')):
            with self.subTest(bad=bad):
                self.change('| K0.2 | K0.1 |', bad)
                with self.assertRaisesRegex(ValueError, reason):
                    dev.plan(self.root)

    def test_impact_through_second_dependency(self):
        for pair in ('K0.1, K0.2', 'K0.2, K0.1'):
            with self.subTest(pair=pair):
                self.change('| K0.3 | K0.2 |', f'| K0.3 | {pair} |')
                actual = set(dev.impact(dev.plan(self.root), 'K0.2').split(', '))
                self.assertTrue({'K0.2', 'K0.3', 'K0.10', dev.FINAL} <= actual)
                self.assertTrue({'K0.1', 'K4.1', 'K6.1'}.isdisjoint(actual))

    def test_stage_inventory(self):
        path = self.root / 'ROADMAP.md'
        base = path.read_text(encoding='utf-8')
        headline = re.search(r'\*\*\d+ planned', base).group()
        stage = re.search(r'\| \d+ \|', base).group()
        for old, new, reason in [(headline, '**0 planned', 'headline count'),
                                 (stage, '| 0 |', 'count differs from roadmap'),
                                 ('| [K0 ', '| [K1 ', 'expected K0 through K7')]:
            self.assertIn(old, base)
            path.write_text(base.replace(old, new, 1), encoding='utf-8')
            with self.assertRaisesRegex(ValueError, reason):
                dev.plan(self.root)
        path.write_text(base, encoding='utf-8')
        (self.first.parent / 'extra.md').touch()
        with self.assertRaisesRegex(ValueError, 'stage file mismatch'):
            dev.plan(self.root)

    def test_mutate_and_restore(self):
        self.assertEqual(self.cli('matrix').returncode, 0)
        for value, expected in [('K0.3', 'cycle'), ('K99', 'unknown dependency')]:
            self.change('| K0.2 | K0.1 |', f'| K0.2 | {value} |')
            result = self.cli('matrix')
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(expected, result.stderr)
        self.first.write_text(self.base, encoding='utf-8')
        self.assertEqual(self.cli('matrix').returncode, 0)

    def test_release_and_gate(self):
        last = self.root / 'docs/steps/07-m5.md'
        base = last.read_text(encoding='utf-8')
        for replacement in ('M5.4', '**M5.4** **M5.6**'):
            last.write_text(base.replace('**M5.4**', replacement), encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'M5 gate'):
                dev.plan(self.root)
        last.write_text(base.replace('| K7.11 | K7.10 |', '| K7.11 | K0.1 |'), encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'release closure'):
            dev.plan(self.root)

    def test_trial_records_failures_and_preserves_inputs(self):
        self.init_git()
        (self.root / 'build').mkdir()
        (self.root / 'build/ignored').touch()
        code = """from pathlib import Path
if Path('build/ignored').exists() or Path('.git').exists():
    raise SystemExit(3)
Path('ROADMAP.md').write_text('trial')
print('observed change')
raise SystemExit(7)
"""
        result = self.cli('trial', 'K0.1', 'mutation', '--', sys.executable, '-c', code)
        self.assertEqual(result.returncode, 7, result.stderr)
        self.assertNotEqual((self.root / 'ROADMAP.md').read_text(encoding='utf-8'), 'trial')
        run, = (self.root / '.evidence').iterdir()
        record = json.loads((run / 'trial.json').read_text(encoding='utf-8'))
        self.assertEqual(record['exit_code'], 7)
        self.assertEqual((run / 'packet.md').read_text(encoding='utf-8'),
                         self.cli('packet', 'K0.1').stdout)
        self.assertEqual(record['state'], 'finished')
        self.assertNotIn('build/ignored', record['inputs'])
        self.assertFalse(any(p.startswith('.git/') for p in record['inputs']))
        self.assertIn('tools/dev.py', record['inputs'])
        log = (run / 'output.log').read_bytes()
        self.assertEqual(log, b'observed change\n')
        self.assertEqual(record['log_sha256'], hashlib.sha256(log).hexdigest())
        self.assertEqual(self.cli('trial', 'K0.1', 'restore', '--', './dev', 'matrix').returncode, 0)
        self.assertEqual(len(list((self.root / '.evidence').iterdir())), 2)

    def trial(self, kind, code, **options):
        command = ['--', sys.executable, '-c', code]
        with patch.dict(os.environ, self.env, clear=True), redirect_stdout(None), redirect_stderr(None):
            return dev.trial(self.root, 'K0.1', kind, command, **options)

    def test_input_validation_and_timeout_are_inconclusive(self):
        self.init_git()

        def reject(inputs):
            self.assertIn('tools/dev.py', inputs)
            raise ValueError('input changed')

        for options, reason in [({'validate_inputs': reject}, 'input changed'),
                                ({'timeout': 0.01}, 'timed out')]:
            with self.subTest(reason=reason):
                status, run = self.trial('mutation', 'import time; time.sleep(1)', **options)
                self.assertEqual(status, 126)
                record = json.loads((run / 'trial.json').read_text(encoding='utf-8'))
                self.assertEqual(record['state'], 'harness_error')
                self.assertIsNone(record['exit_code'])
                self.assertIn(reason, record['error'])
                self.assertEqual((run / 'output.log').exists(), 'timeout' in options)

    def test_timeout_stops_child_writing_after_trial(self):
        self.init_git()
        marker = self.root / 'marker'
        child = f"""import fcntl, time
with open({str(marker)!r}, 'wb') as stream:
    fcntl.flock(stream, fcntl.LOCK_EX)
    print('child started', flush=True)
    time.sleep(2)
    stream.write(b'late')
    print('late', flush=True)
"""
        parent = f"""import subprocess, sys
subprocess.run([sys.executable, '-I', '-S', '-c', {child!r}], check=True)
"""
        status, run = self.trial('proof', parent, timeout=1)
        self.assertEqual(status, 126)
        record = json.loads((run / 'trial.json').read_text(encoding='utf-8'))
        self.assertEqual(record['state'], 'harness_error')
        self.assertIsNone(record['exit_code'])
        self.assertIn('timed out', record['error'])
        # A surviving child holds the lock through both late writes.
        with marker.open('rb') as stream:
            fcntl.flock(stream, fcntl.LOCK_SH)
            self.assertEqual(stream.read(), b'')
        self.assertEqual((run / 'output.log').read_bytes(), b'child started\n')

    def test_explicit_environment(self):
        self.init_git()
        status, run = self.trial('proof', 'import os; print(os.environ["EXAMPLE"])',
                                 env={'EXAMPLE': 'ok'})
        self.assertEqual(status, 0)
        self.assertEqual((run / 'output.log').read_bytes(), b'ok\n')

    def test_invalid_trial(self):
        self.init_git()
        result = self.cli('trial', 'K0.1', 'proof', '--')
        self.assertEqual(result.returncode, 126)
        self.assertIn('supply --', result.stderr)
        (self.root / 'alias').symlink_to('ROADMAP.md')
        result = self.cli('trial', 'K0.1', 'proof', '--', 'true')
        self.assertEqual(result.returncode, 126)
        self.assertIn('expected regular input', result.stderr)
        record, = (self.root / '.evidence').glob('*/trial.json')
        data = json.loads(record.read_text(encoding='utf-8'))
        self.assertIsNone(data['exit_code'])
        self.assertIn('expected regular input', data['error'])

    def test_missing_command_is_not_a_rejection(self):
        self.init_git()
        result = self.cli('trial', 'K0.1', 'mutation', '--', './absent-tool')
        self.assertEqual(result.returncode, 126, result.stderr)
        first, = (self.root / '.evidence').glob('*/trial.json')
        failure = json.loads(first.read_text(encoding='utf-8'))
        self.assertEqual(failure['state'], 'harness_error')
        self.assertIsNone(failure['exit_code'])
        self.assertIn('absent-tool', failure['error'])
        for raw, expected in [(1, 1), (126, 127)]:
            existing = set((self.root / '.evidence').glob('*/trial.json'))
            result = self.cli('trial', 'K0.1', 'mutation', '--', sys.executable,
                              '-c', f'raise SystemExit({raw})')
            self.assertEqual(result.returncode, expected)
            newest, = set((self.root / '.evidence').glob('*/trial.json')) - existing
            record = json.loads(newest.read_text(encoding='utf-8'))
            self.assertEqual(record['exit_code'], raw)
            self.assertEqual(record['state'], 'finished')

    def test_repository_override_rejected(self):
        self.init_git()
        self.env['GIT_DIR'] = '.git'
        result = self.cli('trial', 'K0.1', 'witness', '--', 'true')
        self.assertEqual(result.returncode, 126)
        self.assertIn('Git repository overrides', result.stderr)

    def test_trial_requires_real_root_and_external_copy(self):
        self.init_git()
        nested = self.root / 'tools'
        with tempfile.TemporaryDirectory() as outside:
            with self.assertRaisesRegex(ValueError, 'wrong Git root'):
                dev.snapshot(nested, Path(outside))
        self.env['TMPDIR'] = str(self.root)
        result = self.cli('trial', 'K0.1', 'rehearsal', '--', 'true')
        self.assertEqual(result.returncode, 126, result.stderr)
        self.assertIn('temporary directory outside', result.stderr)

    def test_incomplete_copy(self):
        self.init_git()
        (self.root / 'tools/test_dev.py').unlink()
        result = self.cli('trial', 'K0.1', 'rehearsal', '--', 'true')
        self.assertEqual(result.returncode, 126)
        self.assertIn('incomplete snapshot', result.stderr)

    def test_evidence_directory_must_not_be_a_link(self):
        self.init_git()
        (self.root / '.evidence').symlink_to('tools', target_is_directory=True)
        result = self.cli('trial', 'K0.1', 'rehearsal', '--', 'true')
        self.assertEqual(result.returncode, 126)
        self.assertIn('unsafe evidence directory', result.stderr)


if __name__ == '__main__':
    def load_tests(loader, tests, pattern):
        return loader.discover(str(dev.ROOT / 'tools'), pattern='test_*.py')

    run = unittest.main(verbosity=2, exit=False).result
    sys.exit(0 if run.testsRun and run.wasSuccessful() and not run.skipped else 1)
