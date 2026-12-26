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

    def metrics(self, *args, fails=False, diagnostic=None):
        result = subprocess.run(['./dev', 'metrics', 'K0.1', *args], env=self.env,
                                cwd=self.root, capture_output=True, text=True)
        self.assertNotIn('private-marker', result.stdout + result.stderr)
        self.assertEqual(result.returncode != 0, fails, result)
        if diagnostic is not None:
            self.assertIn(diagnostic, result.stderr)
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

    def session(self, name, *events):
        path = self.root / f'private-marker-{name}.jsonl'
        header = dict(type='session_meta', payload=dict(id=f'private-marker-{name}',
                      timestamp='2026-01-01T00:00:00Z'))
        chat = dict(type='response_item', payload=dict(text='private-marker'))
        path.write_text(''.join(json.dumps(row) + '\n' for row in (header, chat, *events)))
        return path

    def sample(self, second, inputs, cached, outputs):
        totals = dict(input_tokens=inputs, cached_input_tokens=cached, output_tokens=outputs,
                      total_tokens=inputs + outputs, reasoning_output_tokens=outputs)
        return dict(type='event_msg', timestamp=f'2026-01-01T00:00:{second:02d}Z',
                    payload=dict(type='token_count', info=dict(total_token_usage=totals,
                                                               last_token_usage={'private-marker': 800})))

    def test_usage_counts_each_increment_once_per_worker_in_window(self):
        a = self.sample(10, 101, 60, 9)
        first = self.session('first', self.sample(5, 80, 50, 8), a, a,
                             self.sample(11, 113, 65, 12), self.sample(12, 150, 72, 20))
        second = self.session('second', self.sample(9, 20, 10, 2), self.sample(10, 30, 15, 5))
        args = ('--since', '2026-01-01T00:00:10Z', '--until', '2026-01-01T00:00:12+00:00',
                '--usage', str(first), str(second))
        self.metrics('--record', 'tokens=900')
        outputs = [self.metrics(*args) for _ in range(2)]
        self.assertEqual(outputs[0], outputs[1])
        for text in ('tokens=900', 'worker=1 input_tokens=33 cached_input_tokens=15 output_tokens=4 '
                     'total_tokens=37 uncached_input_tokens=18',
                     'worker=2 input_tokens=10 cached_input_tokens=5 output_tokens=3 total_tokens=13',
                     'selected_total input_tokens=43 cached_input_tokens=20 output_tokens=7 '
                     'total_tokens=50 uncached_input_tokens=23'):
            self.assertIn(text, outputs[0])
        self.assertEqual(len(list(self.folder.iterdir())), 1)
        self.assertEqual(set(self.archive.iterdir()), {self.folder})

    def test_usage_whole_session_and_genuine_zero(self):
        rate_limit = dict(type='event_msg', payload=dict(type='token_count', info=None))
        source = self.session('one', rate_limit, self.sample(1, 11, 8, 4), self.sample(2, 11, 8, 4))
        out = self.metrics('--usage', source)
        self.assertIn('selected_total input_tokens=11 cached_input_tokens=8 output_tokens=4 '
                      'total_tokens=15 uncached_input_tokens=3', out)
        self.assertIn('total_tokens=15', self.metrics('--usage', source, '--since', '2025-12-31T23:00:00Z'))
        self.assertIn('selected_total input_tokens=0 cached_input_tokens=0 output_tokens=0 '
                      'total_tokens=0 uncached_input_tokens=0',
                      self.metrics('--usage', source, '--since', '2026-01-01T00:00:02Z'))
        self.assertFalse(self.archive.exists())

    def test_usage_reports_known_and_missing_workers_with_local_totals(self):
        measured = self.session('measured', self.sample(5, 10, 8, 1), self.sample(10, 20, 14, 4))
        no_baseline = self.session('no-baseline', self.sample(10, 50, 20, 5))
        no_sample = self.session('no-sample', self.sample(5, 30, 10, 3), self.sample(12, 60, 20, 6))
        zero = self.session('zero', self.sample(5, 7, 4, 2), self.sample(11, 7, 4, 2))
        self.metrics('--record', 'tokens=900')
        trial = self.archive / 'K0.1-witness-private-marker'
        trial.mkdir()
        (trial / 'trial.json').write_text(json.dumps(dict(step='K0.1', kind='witness', state='finished',
                                                         started=2, finished=5, exit_code=0)))
        out = self.metrics('--usage', measured, no_baseline, no_sample, zero,
                           '--since', '2026-01-01T00:00:10Z', '--until', '2026-01-01T00:00:12Z',
                           fails=True)
        for line in ('witness zero count=1 total_seconds=3.000', 'tokens=900',
                     'worker=1 input_tokens=10 cached_input_tokens=6 output_tokens=3 '
                     'total_tokens=13 uncached_input_tokens=4',
                     'worker=2 usage=unknown reason=no preceding token sample for the window',
                     'worker=3 usage=unknown reason=no measured token event in the window',
                     'worker=4 input_tokens=0 cached_input_tokens=0 output_tokens=0 '
                     'total_tokens=0 uncached_input_tokens=0'):
            self.assertIn(line, out.splitlines())
        self.assertEqual([line for line in out.splitlines() if line.startswith('selected_total')],
                         ['selected_total=unknown'])
        self.assertEqual(len(list(self.folder.iterdir())), 1)

    def test_usage_empty_session_and_fractional_bounds(self):
        empty = self.session('empty')
        out = self.metrics('--usage', empty, fails=True)
        self.assertIn('worker=1 usage=unknown reason=no measured token event in the window', out)
        self.assertIn('selected_total=unknown', out)
        before, inside = self.sample(5, 10, 7, 2), self.sample(5, 17, 8, 4)
        before['timestamp'] = '2026-01-01T00:00:05.09Z'
        inside['timestamp'] = '2026-01-01T00:00:05.1Z'
        source = self.session('fractions', before, inside)
        out = self.metrics('--usage', source, '--since', '2026-01-01T00:00:05.1000+00:00',
                           '--until', '2026-01-01T00:00:05.10001Z')
        self.assertIn('selected_total input_tokens=7 cached_input_tokens=1 output_tokens=2 '
                      'total_tokens=9 uncached_input_tokens=6', out)
        self.assertFalse(self.archive.exists())

    def test_usage_hard_rejections_are_private(self):
        source = self.session('one', self.sample(5, 12, 4, 3))
        copy = self.root / 'private-marker-copy'
        shutil.copy(source, copy)
        empty = self.session('empty')
        empty_copy = self.root / 'private-marker-empty-copy'
        shutil.copy(empty, empty_copy)
        for args in [(source, source), (source, copy), (empty, empty_copy),
                     (source, copy, '--since', '2026-01-01T00:00:02Z')]:
            with self.subTest(args=args):
                self.assertEqual(self.metrics('--usage', *args, fails=True,
                                              diagnostic='duplicate session for worker 2'), '')
        for args in [(source, '--record', 'tokens=15'), (empty, self.root / 'private-marker-missing'),
                     (source, '--since', 'private-marker'),
                     (source, '--since', '2026-01-01T00:00:07-01:00'),
                     (source, '--since', '2026-01-01T00:00:07Z', '--until', '2026-01-01T00:00:07Z')]:
            with self.subTest(args=args):
                self.assertEqual(self.metrics('--usage', *args, fails=True), '')
        self.metrics('--since', '2026-01-01T00:00:00Z', '--record', 'tokens=3', fails=True)
        self.assertFalse(self.archive.exists())

    def test_usage_rejects_malformed_shapes_resets_and_bad_times(self):
        baseline = self.sample(6, 9, 5, 3)
        for change in [dict(input_tokens=True), dict(total_tokens=43), dict(cached_input_tokens=17),
                       dict(output_tokens=-1), dict(input_tokens='private-marker')]:
            sample = self.sample(8, 12, 7, 4)
            sample['payload']['info']['total_token_usage'].update(change)
            self.metrics('--usage', self.session('bad', baseline, sample), fails=True)
        for invalid in [self.sample(5, 12, 7, 4), self.sample(8, 4, 0, 1), self.sample(8, 12, 11, 4),
                        dict(type='event_msg', payload=[]), dict(type='event_msg', payload={}),
                        dict(type='session_meta', payload=dict(id='other-private-marker')),
                        dict(type='event_msg', timestamp='private-marker',
                             payload=dict(type='token_count', info={}))]:
            self.assertEqual(self.metrics('--usage', self.session('bad', baseline, invalid), fails=True), '')
        reset = self.session('reset-after-window', baseline, self.sample(8, 4, 0, 1))
        self.assertEqual(self.metrics('--usage', self.session('empty'), reset,
                                      '--until', '2026-01-01T00:00:07Z', fails=True,
                                      diagnostic='decreasing cumulative counters'), '')
        path = self.session('one', baseline)
        with path.open('a') as stream:
            stream.write('private-marker')
        self.metrics('--usage', path, fails=True)
        path.write_text(json.dumps(baseline) + '\n')
        self.metrics('--usage', path, fails=True)
        self.assertFalse(self.archive.exists())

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
