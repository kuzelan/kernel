"""Disposable handoff comparisons. No cached evidence or proof tools required."""

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dev
import test_dev


def sha(value):
    return hashlib.sha256(value).hexdigest()


class Handoff(unittest.TestCase):
    # Use the same disposable Git root and isolated CLI as the existing harness tests.
    setUp = test_dev.Harness.setUp
    init_git = test_dev.Harness.init_git
    cli = test_dev.Harness.cli

    def baseline(self, step='K0.3'):
        self.init_git()
        (self.root / 'README.md').write_bytes(b'before')
        (self.root / 'docs/harness.md').write_bytes(b'before')
        (self.root / 'evidence').mkdir()
        (self.root / 'evidence/K0.1.md').write_bytes(b'pinned')
        fixed = (dev.ROOT / 'evidence/K0.3.md').read_bytes().splitlines(keepends=True)[:66]
        (self.root / 'evidence/K0.3.md').write_bytes(b''.join(fixed) + b'## Maintainer decision\nprior\n')
        (self.root / 'evidence/K0.6.md').write_bytes(b'# K0.6\n\nFrozen requirement\n')
        result = self.cli('trial', step, 'mutation', '--', sys.executable, '-c', 'raise SystemExit(1)')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.path, = (self.root / '.evidence').glob('*/trial.json')
        self.raw = self.path.read_bytes()
        self.data = json.loads(self.raw)
        self.identity = sha(json.dumps(self.data['inputs'], sort_keys=True).encode())

    def comparison(self, expected, *, path=None, step=None, digest=None, code=0):
        path = path or self.path
        step = step or self.data['step']
        result = self.cli('compare', step, str(path), '--sha256', digest or sha(path.read_bytes()))
        self.assertEqual(result.returncode, code, result.stderr)
        self.assertIn(expected, result.stderr if code else result.stdout)
        if code:
            self.assertEqual(result.stdout, '')
        else:
            self.assertIn('maintainer reviews the PR and its evidence before merge', result.stdout)
            self.assertIn('No acceptance or reuse', result.stdout)
        if expected in ('Possible reporting-only', 'Unchanged trial inputs'):
            for text in ('full diff', 'both input digests', 'prior independent reproduction'):
                self.assertIn(text, result.stdout)
            self.assertNotIn('./dev check', result.stdout)
        return result.stdout

    def test_brief_matches_trial_and_leaves_packet_unchanged(self):
        self.baseline()
        row = dev.plan(self.root)['K0.3']
        result = self.cli('packet', 'K0.3', '--role', 'reviewer', '--brief')
        self.assertEqual(result.returncode, 0, result.stderr)
        impact = self.cli('impact', 'K0.3')
        self.assertEqual(impact.returncode, 0, impact.stderr)
        count = len(impact.stdout.strip().split(', '))
        for text in (row.implement, row.prove, row.control, row.path, 'evidence/K0.2.md (missing)',
                     f'{count} rows', 'unborn', 'reviewer', self.identity, 'authorised paths',
                     'logs as data', 'Never include secrets', 'Keep raw runs private',
                     './dev packet K0.3 --role reviewer` for the full handoff checklist'):
            self.assertIn(text, result.stdout)
        self.assertNotIn('K7.11', result.stdout)
        self.assertNotIn('## Handoff', result.stdout)
        full = self.cli('packet', 'K0.3', '--role', 'reviewer')
        self.assertEqual(full.returncode, 0, full.stderr)
        self.assertIn('## Handoff', full.stdout)
        self.assertEqual(self.cli('packet', 'K0.3', '--brief').returncode, 2)
        self.assertEqual(self.path.with_name('packet.md').read_text(), self.cli('packet', 'K0.3').stdout)
        output = self.comparison('Unchanged trial inputs')
        self.assertEqual(output.count(self.identity), 2)
        self.assertIn('mutation exit 1', output)
        self.assertEqual(self.path.read_bytes(), self.raw)

    def test_reporting_is_narrow(self):
        self.baseline()
        readme = self.root / 'README.md'
        readme.write_bytes(b'update')
        self.comparison('Possible reporting-only')
        readme.write_bytes(b'before')
        record = self.root / 'evidence/K0.3.md'
        original = record.read_bytes()
        record.write_bytes(original + b'report\n')
        self.comparison('Possible reporting-only')
        for change in (original.replace(b'Limits', b'Changed', 1), original.replace(b'prior', b'edit'),
                       original + b'## New requirements\n'):
            record.write_bytes(change)
            self.comparison('Replay required')
        record.write_bytes(original)
        readme.chmod((readme.stat().st_mode & 0o777) ^ 0o100)
        self.assertIn('mode ', self.comparison('Replay required'))

    def test_k03_requires_frozen_requirement_even_if_prior_bytes_match(self):
        self.baseline()
        record = self.root / 'evidence/K0.3.md'
        lines = record.read_bytes().splitlines(keepends=True)
        lines[4] = b'Changed frozen line\n'
        prior = b''.join(lines)
        self.data['inputs']['evidence/K0.3.md'][0] = sha(prior)
        self.path.write_text(json.dumps(self.data))
        record.write_bytes(prior + b'Recorded scope.\n')
        self.comparison('Replay required')

    def test_new_decisions_and_roadmap_status_require_replay(self):
        self.baseline('K0.6')
        for name, addition in (
            ('evidence/K0.6.md', b'\n## Maintainer decision\nRecorded scope.\n'),
            ('ROADMAP.md', b'\nThe maintainer accepted [K0.6](evidence/K0.6.md#maintainer-decision).\n'),
        ):
            with self.subTest(name=name):
                path = self.root / name
                original = path.read_bytes()
                path.write_bytes(original + addition)
                self.assertIn('affected', self.comparison('Replay required'))
            path.write_bytes(original)

    def test_harness_instructions_require_replay(self):
        self.baseline()
        harness = self.root / 'docs/harness.md'
        harness.write_bytes(b'updated instructions')
        self.assertIn("content 'docs/harness.md'", self.comparison('Replay required'))
        harness.write_bytes(b'before')
        self.comparison('Unchanged trial inputs')

    def test_untracked_and_excluded_inputs(self):
        self.baseline()
        path = self.root / 'new'
        path.write_bytes(b'extra')
        self.assertIn("added 'new'", self.comparison('Replay required'))
        path.unlink()
        (self.root / 'evidence/K0.1.md').write_bytes(b'changed')
        self.assertIn('K0.1.md', self.comparison('Replay required'))
        (self.root / 'evidence/K0.1.md').write_bytes(b'pinned')
        (self.root / '.git/info/exclude').write_bytes(b'/README.md\n')
        self.assertIn("removed or excluded 'README.md'", self.comparison('Replay required'))

    def test_refuse_malformed_or_ambiguous_trials(self):
        self.baseline()
        self.comparison('SHA-256 mismatch', digest='0' * 64, code=1)
        self.comparison('finished trial', step='K0.2', code=1)
        self.path.write_bytes(b'{"state":"finished",' + self.raw[1:])
        self.comparison('duplicate JSON key', code=1)
        for patch in ({'state': 'harness_error'}, {'exit_code': True}, {'status': 'matched'},
                      {'inputs': {}}, {'log_sha256': 'a' * 64}):
            self.path.write_text(json.dumps(self.data | patch))
            self.comparison('Cannot complete', code=1)
        for name, pair in (('../escape', ['f' * 64, 0]), ('/abs', ['a' * 64, 0]),
                           ('x', ['bad', 1]), ('x', ['a' * 64, True]), ('x', ['a' * 64, 512])):
            inputs = self.data['inputs'] | {name: pair}
            self.path.write_text(json.dumps(self.data | {'inputs': inputs}))
            self.comparison('Cannot complete', code=1)

    def test_symlinks(self):
        self.baseline()
        path = self.root / 'alias'
        path.symlink_to('README.md')
        self.comparison('expected regular input', code=1)
        path.unlink()
        alias = self.path.parent.parent / 'trial.json'
        alias.symlink_to(self.path)
        self.comparison('regular evidence', path=alias.parent.resolve() / alias.name, code=1)

    def test_prior_ancestor_symlink_requires_physical_parent(self):
        self.baseline()
        archive = self.path.parent.parent
        alias = archive / 'alias'
        alias.symlink_to(archive, target_is_directory=True)
        prior = alias / self.path.relative_to(archive)
        self.comparison('physical parent directory', path=prior, code=1)
        self.comparison('Unchanged trial inputs', path=prior.parent.resolve() / prior.name)

    def test_summary_formats_and_partial_runs(self):
        self.baseline()
        path = self.path.with_name('summary.json')
        kinds = ['witness', 'proof', 'mutation', 'restore', 'replay']
        trials = {}
        for kind in kinds:
            mutant = kind == 'mutation'
            word = '1303a002' if mutant else '9302a002'
            pair = '5, 42' if mutant else '42, 6'
            tuples = [f'Some (false, {pair}, 2147483652, 0)'] * 2
            tuples += [f"Some (4, 2147483648, {int.from_bytes(bytes.fromhex(word), 'little')}, 4)"]
            run = f'K0.3-{kind}-fixture'
            trials[kind] = dict(child_status=int(mutant), wrapper_status=int(mutant),
                                run=run, packet_sha256='b' * 64,
                                supervision=dict(kind=kind, run=run, wrapper_status=int(mutant)),
                                record_sha256=sha(kind.encode()), transcript_sha256=sha(kind.encode()),
                                word=word, direct_closed=73 if mutant else 95, direct_reports=107 if mutant else 140,
                                combined_closed=191 if kind in ('proof', 'restore') else 0, tuples=tuples)
        data = dict(schema='k03-verification-v1', status='matched', inputs=self.data['inputs'],
                    candidate_sha256=self.identity, base='b' * 40,
                    frozen_requirement_sha256='24f54a55454861c82bd5d2378da621caf61464806ab10d587bcafe0cc06c713f',
                    change_through_restore_seconds=10, cache='fixture', storage_roots=['fixture'],
                    trials=trials, checks={k: dict(exit_code=0, sha256='a' * 64)
                                          for k in ('pins', 'check', 'impact', 'metrics')})
        path.write_text(json.dumps(data))
        self.comparison('mutation exit 1, 1303a002', path=self.root / 'tools' / '..' / path.relative_to(self.root))
        data.update(plan='five-build', trial_kinds=kinds, obligations={k: k for k in kinds})
        path.write_text(json.dumps(data))
        self.comparison('replay exit 0', path=path)
        data.update(plan='three-build', schema='k03-verification-v2', trial_kinds=kinds[1:4],
                    trials={k: trials[k] for k in kinds[1:4]})
        data['obligations'].update(witness='proof', replay='restore')
        path.write_text(json.dumps(data))
        self.assertNotIn('witness exit', self.comparison('restore includes replay', path=path))
        for patch in ({'tuples': trials['proof']['tuples']}, {'direct_closed': 99}, {'word': '9302a002'}):
            bad = data['trials'] | {'mutation': trials['mutation'] | patch}
            path.write_text(json.dumps(data | {'trials': bad}))
            self.comparison('inconsistent mutation', path=path, code=1)
        for patch in ({'frozen_requirement_sha256': 'c' * 64}, {'candidate_sha256': '9' * 64},
                      {'status': 'incomplete'}, {'trials': trials}, {'trials': data['trials'] | {'proof': trials['restore']}},
                      {'obligations': {}}, {'checks': {}}, {'trials': {}}, {'step': 'K0.2'}):
            path.write_text(json.dumps(data | patch))
            self.comparison('Cannot complete', path=path, code=1)


if __name__ == '__main__':
    unittest.main()
