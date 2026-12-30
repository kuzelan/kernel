"""K1.8's files and controls, with made-up Rocq output. No proof is checked in these tests."""

import os
from pathlib import Path
import re
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_externs
from k06_verify import direct
import k1_image
import k1_rocq
import k1_slot
from test_k11_rocq import CLOSED

OTHERS = SimpleNamespace(
    driver=SimpleNamespace(CONTROLS={}, IMAGES={"image": None}, sources=lambda data: {"Other": data.decode()},
                           assemblies=lambda _: {}, cases=lambda _: {}, rejection=None),
    MODULES=("Other",), dependencies=lambda arguments, control: {})
LINKED = [b"other", k1_image.expected_rocq("normal")]


class Slot(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(Path(__file__).resolve().parents[1])

    def test_only_its_own_trials_have_the_files(self):
        for control in (None, *k1_slot.CONTROLS):
            found = k1_slot.add(OTHERS, control)
            self.assertEqual(list(found.driver.sources(*LINKED)), ["Other", *k1_slot.THEOREMS])
            self.assertEqual(found.driver.cases(control), {"slot_image": control or "normal"})
        for control in ("match", "width", *k1_rocq.CONTROLS):
            self.assertIs(k1_slot.add(OTHERS, control), OTHERS)

    def test_each_control_changes_its_lines(self):
        clean = k1_slot.assembly(None).splitlines()
        self.assertEqual(k1_slot.CONTROLS.keys(), k1_image.CHANGES.keys() - {"normal"})
        for control in k1_slot.CONTROLS:
            pairs = zip(clean, k1_slot.assembly(control).splitlines(), strict=True)
            self.assertEqual(sum(before != after for before, after in pairs), len(k1_image.CHANGES[control]))
            self.assertNotEqual(k1_slot.table(control), k1_slot.table(None))

    def test_only_the_predicted_answers_count(self):
        source = Path("proof/k1/Placed.v").read_text()
        line = source[:source.index(k1_rocq.TABLE)].count("\n") + 1
        for control in k1_slot.CONTROLS:
            good = (f'File "./Placed.v", line {line}, characters 19-30:\nError: Unable to unify\n '
                    f'"{k1_slot.table(None)}"\nwith\n "{k1_slot.table(control)}".\n\n')
            k1_slot.rejection(control, "Placed", source, 1, good)
            others = [k1_slot.table(name) for name in (None, *k1_slot.CONTROLS) if name != control]
            for code, output in [(0, good), (1, ""), (1, CLOSED + good),
                                 *((1, good.replace(k1_slot.table(control), other)) for other in others)]:
                with self.assertRaisesRegex(ValueError, "expected only the table"):
                    k1_slot.rejection(control, "Placed", source, code, output)

    def test_each_theorem_has_its_list_of_model_functions(self):
        model = ["plat_term_write", "valid_reservation", "riscv_f16Add"]
        added = k1_slot.add(OTHERS, None)
        files, expected = added.driver.sources(*LINKED), added.dependencies(model, None)
        self.assertEqual(expected["masked_call"], set(model))
        self.assertEqual(expected["does_return"], {"plat_term_write", "riscv_f16Add"})
        self.assertEqual(expected["masked_fetch"], {"plat_term_write"})
        self.assertEqual(expected["unlocked_fetch"], set())

        def printed(needed):
            return "Axioms:\n" + "".join(f"{name} : unit\n" for name in needed) if needed else CLOSED

        outputs = {name: "".join(printed(expected[theorem]) for theorem in k05_externs.reports(text))
                   for name, text in files.items()}
        self.assertEqual(len(direct(outputs, files, expected, k1_slot.THEOREMS)), len(expected))
        outputs["Unlocked"] = printed(["plat_term_write"]) + CLOSED
        with self.assertRaisesRegex(ValueError, "missing assumptions"):
            direct(outputs, files, expected, k1_slot.THEOREMS)

    def test_the_list_of_kernel_code_has_each_linked_word(self):
        rows = re.findall(r"^\| K1\.8 \| (\d+) \| `(\w{8})` \| .* \| `(\w+)` \|$",
                          Path("kernel/README.md").read_text(), re.M)
        self.assertEqual([(int(at), int(word, 16)) for at, word, _ in rows],
                         [(4 * n, word) for n, word in enumerate(k1_image.WORDS)])
        covered = [theorem for *_, theorem in rows]
        self.assertEqual(covered, ["slot_programmed"] * 6 + ["check_exact"] * 5 + ["slot_programmed", "stays_stuck"])
        self.assertLessEqual(set(covered), set(" ".join(k1_slot.THEOREMS.values()).split()))


if __name__ == "__main__":
    unittest.main()
