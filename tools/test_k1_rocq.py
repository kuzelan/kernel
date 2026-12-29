"""Stage K1's files and controls, with made-up Rocq output. No proof is checked in these tests."""

import os
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_externs
from k06_verify import direct
import k1_rocq
from test_k11_rocq import CLOSED, OTHERS

# The name of a definition or theorem, the constructor of a record and its fields.
DECLARED = re.compile(r"^(?:Theorem|Lemma|Definition|Fixpoint|Inductive|Record|Ltac)\s+(\w+)|:= (\w+)(?= \{)|"
                      r"[{;]\s*(\w+) :\s", re.M)


def names(path):
    return {name for found in DECLARED.findall(path.read_text()) for name in found if name}


class Stage(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(Path(__file__).resolve().parents[1])

    def test_each_control_changes_one_place_and_stops_there(self):
        clean, order = k1_rocq.sources(None), list(k1_rocq.THEOREMS)
        self.assertEqual({path.stem for path in Path("proof/k1").glob("*.v")}, set(order))
        self.assertEqual(k1_rocq.sources("match"), {})
        for control, (broken, *_) in k1_rocq.CONTROLS.items():
            changed = k1_rocq.sources(control)
            self.assertEqual(list(changed), order[:order.index(broken) + 1])
            self.assertEqual([name for name in changed if changed[name] != clean[name]], [broken])

    def test_only_the_predicted_answers_count(self):
        for control, (name, _, _, answers) in k1_rocq.CONTROLS.items():
            source = k1_rocq.sources(control)[name]
            line = source[:source.index(k1_rocq.TABLE)].count("\n") + 1
            good = (f'File "./{name}.v", line {line}, characters 19-30:\nError: Unable to unify\n '
                    f'"{k1_rocq.ANSWERS[name]}"\nwith\n "{answers}".\n\n')
            k1_rocq.rejection(control, name, source, 1, good)
            for code, output in [(0, good), (2, good), (1, ""), (1, CLOSED + good), (1, good.replace("Error", "Warning")),
                                 (1, good.replace(f"line {line}", f"line {line + 1}")),
                                 (1, good.replace(answers, k1_rocq.ANSWERS[name]))]:
                with self.assertRaisesRegex(ValueError, "expected only the table"):
                    k1_rocq.rejection(control, name, source, code, output)
            with self.assertRaisesRegex(ValueError, "missing fixed table"):
                k1_rocq.rejection(control, name, source.replace(k1_rocq.TABLE, "Proof. auto. Qed."), 1, good)

    def test_no_theorem_may_use_anything_unproved(self):
        added = k1_rocq.add(OTHERS, None)
        files = k1_rocq.sources(None)
        outputs = {name: CLOSED * len(k05_externs.reports(text)) for name, text in files.items()}
        expected = added.dependencies([], None)
        self.assertEqual(len(direct(outputs, files, expected, files)), len(expected))
        for name in files:
            used = outputs | {name: outputs[name].replace(CLOSED, "Axioms:\nplat_term_write : unit\n", 1)}
            with self.assertRaisesRegex(ValueError, "missing assumptions"):
                direct(used, files, expected, files)

    def test_every_name_is_new(self):
        """The recheck at the end of the stage puts all machine proofs in one file."""
        own = [path for path in Path("proof").glob("*/*.v") if path.parent.name == "k1"]
        others = set().union(*(names(path) for path in Path("proof").glob("*/*.v") if path not in own))
        self.assertLessEqual({"Extent", "extent", "extent_start", "extent_size", "in_part", "parts_apart"}, others)
        for path in own:
            self.assertEqual(names(path) & others, set())
            others |= names(path)


if __name__ == "__main__":
    unittest.main()
