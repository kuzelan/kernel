"""K0.11's definitions in Rocq, with made-up Rocq output. No proof is checked in these tests."""

import os
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_externs
from k06_verify import direct
import k11_rocq

CLOSED = "Closed under the global context\n"
OTHERS = SimpleNamespace(driver=SimpleNamespace(CONTROLS={}, FOLDERS=(), sources=lambda: {"Other": ""}),
                         MODULES=("Other",), dependencies=lambda arguments, control: {})


class Definitions(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(Path(__file__).resolve().parents[1])

    def test_the_control_changes_one_line_and_leaves_out_what_builds_on_it(self):
        clean, changed = k11_rocq.sources(None), k11_rocq.sources("match")
        self.assertEqual((tuple(clean), tuple(changed)), (k11_rocq.MODULES, ("Shared", "Handoff", "Sample")))
        self.assertEqual([name for name in changed if changed[name] != clean[name]], ["Shared"])
        pairs = zip(clean["Shared"].splitlines(), changed["Shared"].splitlines(), strict=True)
        self.assertEqual(sum(before != after for before, after in pairs), 1)

    def test_only_the_named_rejection_counts(self):
        source = k11_rocq.sources("match")["Sample"]
        line = source[:source.index("  decided.\nQed.", source.index("Theorem mismatched_checked"))].count("\n") + 1
        good = (f'{CLOSED}File "./Sample.v", line {line}, characters 2-9:\n'
                'Error: Unable to unify "true" with "false".\n\n')
        k11_rocq.rejection(source, 1, good)
        for code, output in [(0, good), (2, good), (1, ""), (1, good.removeprefix(CLOSED)), (1, good + "x"),
                             (1, good.replace(f"line {line}", f"line {line - 1}")), (1, good.replace("true", "tt")),
                             (1, good.replace("Error: ", "Warning: ")), (1, CLOSED + CLOSED)]:
            with self.assertRaisesRegex(ValueError, "only the grant part"):
                k11_rocq.rejection(source, code, output)
        for changed in (source.replace("  decided.\nQed.", "  auto.\nQed."),
                        source.replace(" matched_checked : Checked example_profile production", " held : True"),
                        source.replace("[decided | reflexivity", "[idtac | reflexivity")):
            with self.assertRaisesRegex(ValueError, "missing fixed proof"):
                k11_rocq.rejection(changed, 1, good)

    def test_no_theorem_may_use_anything_unproved(self):
        added = k11_rocq.add(OTHERS, None)
        files = {name: text for name, text in added.driver.sources().items() if name != "Other"}
        outputs = {name: CLOSED * len(k05_externs.reports(text)) for name, text in files.items()}
        expected = added.dependencies([], None)
        self.assertEqual(len(direct(outputs, files, expected, files)), len(expected))
        text = files["Facts"].replace("Theorem shared_free ", "Definition shared_free ")
        shorter = files | {"Facts": text.replace("Print Assumptions shared_free.\n", "")}
        with self.assertRaisesRegex(ValueError, "missing direct proof reports"):
            direct(outputs | {"Facts": outputs["Facts"].replace(CLOSED, "", 1)}, shorter, expected, shorter)
        for name in ("Sample", "Facts", "Instances"):
            used = outputs | {name: outputs[name].replace(CLOSED, "Axioms:\nplat_term_write : unit\n", 1)}
            with self.assertRaisesRegex(ValueError, "missing assumptions"):
                direct(used, files, expected, files)


if __name__ == "__main__":
    unittest.main()
