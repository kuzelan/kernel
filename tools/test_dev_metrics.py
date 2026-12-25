"""Exercise private metrics only in synthetic local repositories."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class Metrics(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.archive = self.root / '.evidence'
        self.folder = self.archive / 'metrics'
        self.env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
        self.env['GIT_CONFIG_GLOBAL'] = os.devnull
        self.env['GIT_CONFIG_NOSYSTEM'] = '1'
        self.git('init', '-q')
        source = Path(__file__).resolve().parents[1]
        (self.root / 'tools').mkdir()
        for name in ('dev', 'tools/dev.py', 'tools/dev_metrics.py', 'ROADMAP.md', '.gitignore'):
            shutil.copy(source / name, self.root / name)
        shutil.copytree(source / 'docs/steps', self.root / 'docs/steps')

    def git(self, *args):
        subprocess.run(['git', *args], cwd=self.root, env=self.env, check=True)

    def metrics(self, *args, fails=False):
        result = subprocess.run(['./dev', 'metrics', 'K0.1', *args], env=self.env,
                                cwd=self.root, capture_output=True, text=True)
        self.assertNotIn('private-marker', result.stdout + result.stderr)
        self.assertEqual(result.returncode != 0, fails, result)
        return result.stdout

    def test_absent_and_invalid_never_write(self):
        out = self.metrics()
        self.assertIn('No local trials', out)
        self.assertIn('tokens=unknown', out)
        for items in [(), ('tokens=-1',), ('human_minutes=1.5',), ('private-marker=1',),
                      ('tokens=3', '--record', 'tokens=4'), ('tokens=private-marker',)]:
            self.metrics('--record', *items, fails=True)
        self.metrics('--rec', 'tokens=1', fails=True)
        self.assertFalse(self.archive.exists())

    def test_private_increments(self):
        self.metrics('--record', 'tokens=40', 'proof_repairs=0')
        original, = self.folder.iterdir()
        before = original.read_bytes()
        self.assertEqual(original.stat().st_mode & 0o077, 0)
        self.assertEqual(self.folder.stat().st_mode & 0o077, 0)
        self.assertEqual(json.loads(before),
                         dict(step='K0.1', increments=dict(tokens=40, proof_repairs=0)))
        self.metrics('--record', 'tokens=2')
        self.assertEqual(len(list(self.folder.iterdir())), 2)
        self.assertEqual(original.read_bytes(), before)
        (self.folder / 'K0.10-other.json').write_bytes(before)
        (self.folder / 'K0.1-private-marker.json').write_bytes(before.replace(b'40', b'true'))
        (self.folder / 'K0.1-link.json').symlink_to(original)
        out = self.metrics()
        for summary in ('tokens=42', 'proof_repairs=0', 'spec_findings=unknown', 'skipped=2'):
            self.assertIn(summary, out)

    def test_refuse_exposed_or_tracked_directory(self):
        (self.root / '.gitignore').write_text('')
        self.metrics('--record', 'tokens=2', fails=True)
        self.assertFalse(self.archive.exists())
        (self.root / '.gitignore').write_text('/.evidence/\n')
        self.folder.mkdir(parents=True)
        self.folder.chmod(0o755)
        self.metrics('--record', 'tokens=2', fails=True)
        self.folder.chmod(0o700)
        tracked = self.folder / 'private-marker'
        tracked.touch()
        self.git('add', '-f', '--', str(tracked))
        self.metrics('--record', 'tokens=2', fails=True)
        self.assertEqual(list(self.folder.iterdir()), [tracked])

    def test_refuse_linked_directories(self):
        target = self.root / 'private-marker'
        target.mkdir()
        for link in (self.archive, self.folder):
            link.parent.mkdir(exist_ok=True)
            link.symlink_to(target)
            self.metrics('--record', 'tokens=2', fails=True)
            self.assertEqual(list(target.iterdir()), [])
            link.unlink()

    def test_observe_raw_exits_and_skip_unsafe_inputs(self):
        def trial(kind, **changes):
            run = Path(tempfile.mkdtemp(prefix=f'K0.1-{kind}-private-marker', dir=self.archive))
            data = dict(kind=kind, step='K0.1', state='finished', started=1, finished=3,
                        exit_code=1, argv=['private-marker'])
            data.update(changes)
            path = run / 'trial.json'
            path.write_text(json.dumps(data))
            return path

        self.archive.mkdir()
        first = trial('proof', exit_code=0)
        before = first.read_bytes()
        trial('proof', exit_code=0)
        trial('mutation')
        trial('rehearsal')
        trial('proof', state='harness_error', exit_code=None)
        trial('proof', state='launching')
        trial('proof', exit_code=True)
        trial('proof', step='K0.10')
        trial('proof', finished=float('nan'))
        trial('proof').write_bytes(b'{')
        (self.archive / 'K0.10-proof-other').mkdir()
        (self.archive / 'K0.1-proof-link').symlink_to(first.parent)
        missing = self.archive / 'K0.1-proof-missing'
        missing.mkdir()
        run = self.archive / 'K0.1-proof-linked-file'
        run.mkdir()
        (run / 'trial.json').symlink_to(first)
        out = self.metrics()
        for summary in ('proof zero count=2 total_seconds=4.000', 'mutation nonzero count=1',
                        'rehearsal nonzero count=1', 'proof harness_error count=1',
                        'proof incomplete count=2', 'proof malformed count=4', 'proof skipped count=2'):
            self.assertIn(summary, out)
        self.assertEqual(first.read_bytes(), before)
        self.assertFalse(self.folder.exists())


if __name__ == '__main__':
    unittest.main()
