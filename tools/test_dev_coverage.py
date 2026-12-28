"""The README table against the repository, and what may change its counts."""

from pathlib import Path
import re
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
        return dev_coverage.table(self.root, self.steps, self.gates, dev.FINAL)

    def change(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding='utf-8')
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding='utf-8')

    def test_readme_is_current(self):
        current = dev_coverage.table(dev.ROOT, self.steps, self.gates, dev.FINAL)
        self.assertEqual(dev_coverage.published(dev.ROOT), current, 'copy the output of ./dev coverage into README.md')

    def test_counts_follow_the_repository(self):
        def accepted():
            return int(re.search(r'accepted \| (\d+) of 90 \|', self.table())[1])

        before = accepted()
        self.assertIn('| 7 of 61, the loads |', self.table())
        self.change('proof/k12/Table.v', '  ("LD",', '  (*"LD",')
        self.assertIn('| 6 of 60, the loads |', self.table())
        self.change('evidence/K0.12.md', '\n', '\n**Status: open.**\n')
        self.assertEqual(accepted(), before - 1)
        self.assertIn('| 0 of 60, the loads |', self.table())

    def test_criteria_wait_for_the_final_review(self):
        for key, count in (('K7.3', 0), (dev.FINAL, 5)):
            (self.root / f'evidence/{key}.md').write_text('Finished.\n', encoding='utf-8')
            self.assertIn(f'| M5 criteria | {count} of 5 |', self.table())

    def test_kernel_code_needs_a_count(self):
        record = self.root / 'evidence/K1.8.md'
        record.write_text('**Status: Provisional.**', encoding='utf-8')
        self.assertIn('no kernel code yet', self.table())
        record.write_text('Finished.\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'linked kernel routine'):
            self.table()

    def test_closed_target_check_needs_a_count(self):
        self.assertIn('| 0 of 16 |', self.table())
        self.change('docs/k02-profile.md', '**All rows open.', '**One row closed.')
        with self.assertRaisesRegex(ValueError, 'target check was closed'):
            self.table()


if __name__ == '__main__':
    unittest.main()
