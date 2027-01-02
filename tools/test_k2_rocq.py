"""The manifest controls with made-up Rocq output. No proof is checked in these tests."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_externs
from k06_verify import direct
import k1_rocq
import k1_slot
import k2_rocq
from test_k11_rocq import CLOSED, OTHERS


class Manifest(unittest.TestCase):
    def test_earlier_controls(self):
        for control in ("match", *k1_rocq.CONTROLS):
            self.assertEqual(k2_rocq.sources(control), {})
        clean = k2_rocq.sources(None)
        for control in ("width", "vector", *k1_slot.CONTROLS):
            self.assertEqual(k2_rocq.sources(control), clean)

    def test_only_the_predicted_answers_count(self):
        clean = k2_rocq.sources(None)
        cases = {"overlong": [1, 6, 7], "zerofill": [1, 4, 5], "unmeasured": [1, 2, 3],
                 "rerouted": [1, 11, 12], "overmapped": [1, 13, 14]}
        for control, (name, old, new, answers) in k2_rocq.CONTROLS.items():
            added = k2_rocq.add(OTHERS, control)
            files = added.driver.sources()
            self.assertEqual(added.driver.CONTROLS[control], (name,))
            self.assertEqual([key for key in clean if key in files and files[key] != clean[key]], [name])
            source = files[name]
            self.assertEqual(source, clean[name].replace(old, new))
            if name == "Parser":
                rows = answers[1:-1].split("; ")
                self.assertEqual([i for i, value in enumerate(rows, 1) if value == "true"], cases[control])
            else:
                self.assertEqual(answers.count("(false, 448, true, false)"), 5)
            line = source.splitlines().index(k1_rocq.TABLE) + 1
            fixed = k2_rocq.ANSWERS[name]
            good = (f'File "./{name}.v", line {line}, characters 19-30:\nError: Unable to unify\n'
                    f' "{fixed}"\nwith\n "{answers}".\n\n')
            added.driver.rejection(control, name, source, 1, good)
            for other in (good.replace(f"line {line}", f"line {line + 1}"), good.replace("Error", "Warning"),
                          good.replace(answers, fixed), CLOSED + good):
                with self.assertRaisesRegex(ValueError, "expected only the table"):
                    added.driver.rejection(control, name, source, 1, other)

    def test_every_theorem_is_present_and_closed(self):
        files = k2_rocq.sources(None)
        self.assertEqual(files.keys(), {path.stem for path in Path("proof/k2").glob("*.v")})
        outputs = {name: CLOSED * len(k05_externs.reports(text)) for name, text in files.items()}
        added = k2_rocq.add(OTHERS, None)
        for name in files:
            _, args = added.driver.command(name, Path("cache"), Path("lean"), Path.cwd())
            self.assertEqual(args[-10:], ["-R", "../k11", "K11", "-R", "../k1", "K1", "-R", ".", "K2", name + ".v"])
        expected = added.dependencies(["plat_term_write"], None)
        direct(outputs, files, expected, files)
        shorter = "".join(f"Print Assumptions {name}.\n" for name in k05_externs.reports(files["OneImage"])
                          if name != "one_candidate")
        with self.assertRaisesRegex(ValueError, "missing direct proof reports"):
            direct(outputs | {"OneImage": outputs["OneImage"].replace(CLOSED, "", 1)},
                   files | {"OneImage": shorter}, expected, files)
        for name, output in outputs.items():
            used = output.replace(CLOSED, "Axioms:\nplat_term_write : unit\n", 1)
            with self.assertRaisesRegex(ValueError, "missing assumptions"):
                direct(outputs | {name: used}, files, expected, files)


if __name__ == "__main__":
    unittest.main()
