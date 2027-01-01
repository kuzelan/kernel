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
        for name in ('docs', 'evidence', 'kernel', 'proof/k12'):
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
            return int(re.search(rf'accepted \| (\d+) of {len(self.steps)} \|', self.table())[1])

        before = accepted()
        self.assertIn('| 7 of 61, the loads |', self.table())
        self.change('proof/k12/Table.v', '  ("LD",', '  (*"LD",')
        self.assertIn('| 6 of 60, the loads |', self.table())
        self.change('evidence/K0.12.md', '\n', '\n**Status: open.**\n')
        self.assertEqual(accepted(), before - 1)
        self.assertIn('| 0 of 60, the loads |', self.table())

    def test_kernel_code_counts_when_its_record_is_finished(self):
        commit = self.root / 'evidence/K1.11.md'
        commit.write_text('**Status: open.**', encoding='utf-8')
        switch = self.root / 'evidence/K1.10.md'
        switch.write_text('**Status: open.**', encoding='utf-8')
        record = self.root / 'evidence/K1.8.md'
        record.write_text('**Status: open.**', encoding='utf-8')
        self.assertIn('| 0 of 68 linked instructions |', self.table())
        record.write_text('Finished.\n', encoding='utf-8')
        self.assertIn('| 13 of 68 linked instructions |', self.table())
        switch.write_text('Finished.\n', encoding='utf-8')
        self.assertIn('| 46 of 68 linked instructions |', self.table())
        commit.write_text('Finished.\n', encoding='utf-8')
        self.assertIn('| 68 of 68 linked instructions |', self.table())
        self.change('kernel/README.md', '| `stays_stuck` |', '| `not covered` |')
        self.assertIn('| 67 of 68 linked instructions |', self.table())

    def test_criteria_need_a_count(self):
        (self.root / 'evidence/K7.3.md').write_text('Finished.\n', encoding='utf-8')
        self.assertIn('| M5 criteria | 0 of 5 |', self.table())
        record = self.root / f'evidence/{dev.FINAL}.md'
        record.write_text('**Status: open.**', encoding='utf-8')
        self.assertIn('| M5 criteria | 0 of 5 |', self.table())
        record.write_text('Finished.\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, f'{dev.FINAL} is finished'):
            self.table()

    def test_closed_target_check_needs_a_count(self):
        self.assertIn('| 0 of 16 |', self.table())
        self.change('docs/k02-profile.md', '**All rows open.', '**One row closed.')
        with self.assertRaisesRegex(ValueError, 'target check was closed'):
            self.table()


if __name__ == '__main__':
    unittest.main()
