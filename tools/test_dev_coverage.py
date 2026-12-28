"""The README table against the repository, and what may change its counts."""

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dev
import dev_coverage


class Coverage(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ('docs', 'evidence', 'proof/k12'):
            shutil.copytree(dev.ROOT / name, self.root / name)
        self.steps = dev.plan(dev.ROOT)
        self.gates = dev.gates(self.steps)

    def table(self):
        return dev_coverage.table(self.root, self.steps, self.gates)

    def change(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding='utf-8')
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding='utf-8')

    def test_readme_is_current(self):
        self.assertEqual(dev_coverage.published(dev.ROOT), dev_coverage.table(dev.ROOT, self.steps, self.gates),
                         'copy the output of ./dev coverage into README.md')

    def test_counts_follow_the_repository(self):
        before = self.table()
        done = len(list((self.root / 'evidence').glob('K*.md')))
        self.assertIn(f'| {done} of {len(self.steps)} |', before)
        self.change('evidence/K0.12.md', '\n', f'\n{dev_coverage.OPEN}\n')
        self.assertIn(f'| {done - 1} of {len(self.steps)} |', self.table())
        self.assertIn('| 7 of 61, the loads |', before)
        self.change('proof/k12/Table.v', '  ("LD",', '  (*"LD",')
        self.assertIn('| 6 of 60, the loads |', self.table())

    def test_criterion_needs_all_its_steps(self):
        gate = self.gates['M5.1']
        for key in gate:
            self.assertIn('| M5 criteria | 0 of 5 |', self.table())
            (self.root / f'evidence/{key}.md').write_text('Accepted.\n', encoding='utf-8')
        self.assertIn('| M5 criteria | 1 of 5 |', self.table())

    def test_closed_target_check_needs_a_count(self):
        self.assertIn('| 0 of 16 |', self.table())
        self.change('docs/k02-profile.md', '**All rows open.', '**One row closed.')
        with self.assertRaisesRegex(ValueError, 'target check was closed'):
            self.table()


if __name__ == '__main__':
    unittest.main()
