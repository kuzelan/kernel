"""K1's files and controls, with made-up Rocq output. No proof is checked in these tests."""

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
LINKED = [b"other", k1_image.expected_rocq("normal"), k1_image.expected_rocq("normal", k1_image.SWITCH)]


class Slot(unittest.TestCase):
    def setUp(self):
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(Path(__file__).resolve().parents[1])

    def test_only_its_own_trials_have_the_files(self):
        for control in (None, *k1_slot.CONTROLS):
            added = k1_slot.add(OTHERS, control)
            driver = added.driver
            names = ["Other", *k1_slot.SLOT_THEOREMS]
            cases = {"slot_image": control}
            linked = LINKED[:2]
            if control not in k1_slot.SLOT_CONTROLS:
                names += list(k1_slot.SWITCH_THEOREMS)
                cases = {"slot_image": "normal", "switch_image": control or "normal"}
                linked = LINKED
                if control:
                    names.remove("SwitchPlaced")
            files = driver.sources(*linked)
            self.assertEqual(list(files), names)
            self.assertEqual(driver.cases(control), cases)
            self.assertEqual(files["SlotFiles"], LINKED[1].decode())
            if "SwitchFiles" in files:
                self.assertEqual(files["SwitchFiles"], LINKED[2].decode())
            broken = driver.CONTROLS.get(control, ())
            self.assertEqual(set(added.dependencies([], control)),
                             {t for name in files if name not in broken for t in k05_externs.reports(files[name])})
        for control in ("match", "width", "vector", *k1_rocq.CONTROLS):
            self.assertIs(k1_slot.add(OTHERS, control), OTHERS)

    def test_switch_adds_the_import_only_to_its_own_proofs(self):
        command = k1_slot.add(OTHERS, None).driver.command
        args = Path("cache"), Path("lean"), Path.cwd()
        for name in k1_slot.THEOREMS:
            self.assertEqual("K12" in command(name, *args)[1], name in k1_slot.SWITCH_THEOREMS)
        self.assertEqual(command("switch_image", *args)[1], [*command("slot_image", *args)[1], "switch"])

    def test_each_control_changes_its_lines(self):
        for image, controls in [(k1_image.SLOT, k1_slot.SLOT_CONTROLS), (k1_image.SWITCH, k1_slot.SWITCH_CONTROLS)]:
            clean = image.source.read_text().splitlines()
            self.assertEqual(controls.keys(), image.changes.keys() - {"normal"})
            for control in controls:
                sources = k1_slot.add(OTHERS, control).driver.assemblies(control)
                pairs = zip(clean, sources[image.source].splitlines(), strict=True)
                changed = {i for i, (before, after) in enumerate(pairs) if before != after}
                start = next(i for i, line in enumerate(clean) if line.startswith("    "))
                self.assertEqual(changed, {start + i for i in image.changes[control]})
                if image == k1_image.SWITCH:
                    self.assertEqual(sources[k1_image.SLOT.source], k1_image.SLOT.source.read_text())

    def test_only_the_predicted_answers_count(self):
        for name, controls in [("Placed", k1_slot.SLOT_CONTROLS), ("SwitchRuns", k1_slot.SWITCH_CONTROLS)]:
            source = Path(f"proof/k1/{name}.v").read_text()
            line = source[:source.index(k1_rocq.TABLE)].count("\n") + 1
            fixed = k1_slot.table(name, None)
            for control in controls:
                table = k1_slot.table(name, control)
                good = (f'File "./{name}.v", line {line}, characters 19-30:\nError: Unable to unify\n '
                        f'"{fixed}"\nwith\n "{table}".\n\n')
                driver = k1_slot.add(OTHERS, control).driver
                self.assertEqual(driver.CONTROLS[control], (name,))
                driver.rejection(control, name, source, 1, good)
                others = [k1_slot.table(name, c) for c in (None, *controls) if c != control]
                for code, output in [(0, good), (1, ""), (1, CLOSED + good),
                                     *((1, good.replace(table, other)) for other in others)]:
                    with self.assertRaisesRegex(ValueError, "expected only the table"):
                        driver.rejection(control, name, source, code, output)

    def test_each_theorem_has_its_list_of_model_functions(self):
        model = ["plat_term_write", "valid_reservation", "riscv_f16Add"]
        added = k1_slot.add(OTHERS, None)
        files, expected = added.driver.sources(*LINKED), added.dependencies(model, None)
        self.assertEqual(expected["masked_call"], set(model))
        self.assertEqual(expected["does_return"], {"plat_term_write", "riscv_f16Add"})
        self.assertEqual(expected["masked_fetch"], {"plat_term_write"})
        self.assertEqual(expected["unlocked_fetch"], set())
        self.assertEqual(expected["pmp_compare"], set(model) - {"valid_reservation"})
        for name in ("switch_installs", "switch_branch", "switch_answers", "switch_role"):
            self.assertEqual(expected[name], set(model))
        for name in ("switch_test_exact", "switch_encodes", "switch_witness", "switch_linked"):
            self.assertEqual(expected[name], set())

        def printed(needed):
            return "Axioms:\n" + "".join(f"{name} : unit\n" for name in needed) if needed else CLOSED

        outputs = {name: "".join(printed(expected[theorem]) for theorem in k05_externs.reports(text))
                   for name, text in files.items()}
        self.assertEqual(len(direct(outputs, files, expected, k1_slot.THEOREMS)), len(expected))
        outputs["Unlocked"] = printed(["plat_term_write"]) + CLOSED
        with self.assertRaisesRegex(ValueError, "missing assumptions"):
            direct(outputs, files, expected, k1_slot.THEOREMS)

    def test_the_list_of_kernel_code_has_each_linked_word(self):
        text = Path("kernel/README.md").read_text()
        for image, install, check, writes, reads in [(k1_image.SLOT, "slot_programmed", "check_exact", 6, 5),
                                                     (k1_image.SWITCH, "switch_installs", "switch_check", 11, 20)]:
            step = re.escape(image.step)
            rows = re.findall(rf"^\| {step} \| (\d+) \| `(\w{{8}})` \| `(.*)` \| `(\w+)` \|$", text, re.M)
            instructions = [line.split("#")[0].strip() for line in image.source.read_text().splitlines()
                            if line.startswith("    ")]
            covered = [install] * writes + [check] * reads + [install, "stays_stuck"]
            self.assertEqual(rows, [(str(i * 4), f"{word:08x}", op, theorem)
                                    for i, (word, op, theorem) in enumerate(
                                        zip(image.words, instructions, covered, strict=True))])
            self.assertLessEqual(set(covered), set(" ".join(k1_slot.THEOREMS.values()).split()))


if __name__ == "__main__":
    unittest.main()
