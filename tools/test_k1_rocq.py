"""Stage K1's files and controls, with made-up Rocq output. No proof is checked in these tests."""

import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_externs
from k06_verify import direct
import k1_rocq
import k1_slot
import k12_verify
from test_k11_rocq import CLOSED, OTHERS

class Stage(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(Path(__file__).resolve().parents[1])

    def test_config_comes_first_with_its_original_command(self):
        prior = k12_verify.step(None)
        added = k1_rocq.add(prior, None)
        files = added.driver.sources(b"", b"")
        self.assertEqual(list(files), ["Config", *k1_rocq.THEOREMS, *prior.MODULES[1:]])
        self.assertEqual(files["Config"], Path("proof/k03/Config.v").read_text())
        self.assertEqual(added.MODULES.count("Config"), 1)
        args = "Config", Path("cache"), Path("lean"), Path.cwd()
        self.assertEqual(added.driver.command(*args), prior.driver.command(*args))

    def test_each_control_changes_one_place_and_stops_there(self):
        clean, order = k1_rocq.sources(None), list(k1_rocq.THEOREMS)
        self.assertEqual({path.stem for path in Path("proof/k1").glob("*.v")},
                         {*order, *k1_slot.THEOREMS} - set(k1_slot.LINKED))
        self.assertEqual(k1_rocq.sources("match"), {})
        for control, (broken, *_) in k1_rocq.CONTROLS.items():
            changed = k1_rocq.sources(control)
            self.assertEqual(list(changed), order[:order.index(broken) + 1])
            self.assertEqual([name for name in changed if changed[name] != clean[name]], [broken])
        for text in ("", clean["Address"] * 2):
            with patch.object(Path, "read_text", return_value=text), self.assertRaisesRegex(ValueError, "one place"):
                k1_rocq.sources("unchecked")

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

    def test_window_controls_change_only_the_named_cases(self):
        for control, first, second in [("default", [], [11, 12]), ("shadow", [1], [1, 2, 3]),
                                       ("kept", [1], [10]), ("missing", [3], [19])]:
            name, _, _, changed = k1_rocq.CONTROLS[control]
            before, after = (table[2:-2].split("], [") for table in (k1_rocq.ANSWERS[name], changed))
            for old, new, wanted in zip(before, after, (first, second), strict=True):
                pairs = zip(old.split("; "), new.split("; "), strict=True)
                self.assertEqual([i for i, (a, b) in enumerate(pairs, 1) if a != b], wanted)
        stores = k1_rocq.ANSWERS["Stores"]
        self.assertTrue(stores.endswith("Some ([(WriteOp, 2147557372, 8)], false))"))
        self.assertEqual(k1_rocq.CONTROLS["straddle"][3], stores.removesuffix("false))") + "true))")

    def test_only_the_two_store_theorems_use_model_functions(self):
        added = k1_rocq.add(OTHERS, None)
        files = k1_rocq.sources(None)
        write = "Axioms:\nplat_term_write : unit\n"
        reports = {"store_pieces": write, "store_answers": write + "match_reservation : unit\n"}
        outputs = {name: "".join(reports.get(t, CLOSED) for t in k05_externs.reports(text))
                   for name, text in files.items()}
        expected = added.dependencies([], None)
        self.assertEqual({name for name in expected if expected[name]}, reports.keys())
        self.assertEqual(len(direct(outputs, files, expected, files)), len(expected))
        for name, output in outputs.items():
            old, new = (reports["store_answers"], write) if name == "Stores" else (CLOSED, write)
            with self.assertRaisesRegex(ValueError, "missing assumptions"):
                direct(outputs | {name: output.replace(old, new, 1)}, files, expected, files)
        broken = k1_rocq.add(OTHERS, "straddle")
        self.assertFalse(reports.keys() & broken.dependencies([], "straddle").keys())


if __name__ == "__main__":
    unittest.main()
