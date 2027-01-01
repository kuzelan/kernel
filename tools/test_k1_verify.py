"""The comparisons of the K1 verifier, with made-up trials. No proof is checked in these tests."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k1_rocq
import k1_slot
import k1_verify


class Verifier(unittest.TestCase):
    def test_full_run_stops_before_preflight(self):
        with patch.object(sys, "argv", ["k1_verify.py", "cache", "lean", "store"]), \
                patch.object(k1_verify, "preflight") as prepare, redirect_stderr(io.StringIO()) as error:
            with self.assertRaises(SystemExit):
                k1_verify.main(k1_verify)
        prepare.assert_not_called()
        self.assertIn("tools/k2_verify.py", error.getvalue())

    def test_every_control_has_a_phase(self):
        mutations = {name for name, (_, kind) in k1_verify.PHASES.items() if kind == "mutation"}
        self.assertEqual(mutations, {"match", *k1_verify.k12_verify.driver.CONTROLS, *k1_rocq.CONTROLS,
                                     *k1_slot.CONTROLS})

    def test_window_trials(self):
        files = ["Priority", "Windows", "Stores"]
        self.assertEqual(k1_verify.NAMES[-4:], ["Readback", *files])
        self.assertTrue({"docs/k1-window.md", *(f"proof/k1/{name}.v" for name in files)} <= k1_verify.PINS.keys())
        for control, broken in [("default", "Priority"), ("shadow", "Windows"), ("kept", "Windows"),
                                ("missing", "Windows"), ("straddle", "Stores")]:
            self.assertEqual(k1_verify.PHASES[control], ("K1.9", "mutation"))
            self.assertEqual(k1_verify.ABSENT[control], (*files[files.index(broken):], *k1_slot.THEOREMS))
            self.assertFalse(k1_verify.REACHED.get(control))

    def test_switch_trials(self):
        files = ("SwitchCode", "PmpCalls", "SwitchCheck", "Switch", "SwitchRole", "SwitchFiles",
                 "SwitchRuns", "SwitchPlaced")
        self.assertEqual(tuple(k1_slot.SWITCH_THEOREMS), files)
        self.assertTrue(set(files) <= k1_verify.MODULES)
        proofs = {f"proof/k1/{name}.v" for name in files if name != "SwitchFiles"}
        self.assertTrue({"docs/k1-switch.md", "kernel/switch.s", *proofs} <= k1_verify.PINS.keys())
        for name in ("retained", "stale", "upper", "bytesfirst", "rejectfirst"):
            self.assertEqual(k1_verify.PHASES[name], ("K1.10", "mutation"))
            self.assertEqual(k1_verify.REACHED[name], ("SwitchFiles",))
            self.assertEqual(k1_verify.ABSENT[name][:2], ("SwitchRuns", "SwitchPlaced"))
        for name in k1_verify.ABSENT.keys() - k1_slot.SWITCH_CONTROLS.keys() - k1_slot.COMMIT_CONTROLS.keys():
            self.assertTrue(set(files) <= set(k1_verify.ABSENT[name]))

    def test_commit_trials(self):
        files = ("CommitCode", "CommitSteps", "MachineException", "DeniedFetch", "Containment",
                 "CommitInstructions", "CommitStart", "Commit", "Histories", "CommitObligations",
                 "CommitFiles", "CommitSamples", "CommitRuns", "HistoryRuns", "CommitPlaced")
        self.assertEqual(tuple(k1_verify.ROUTINES[-len(files):]), files)
        proofs = {f"proof/k1/{name}.v" for name in files if name != "CommitFiles"}
        self.assertTrue({"docs/k1-commit.md", "kernel/commit.s", *proofs} <= k1_verify.PINS.keys())
        for kind in ("proof", "restore"):
            self.assertEqual(k1_verify.PHASES[kind], ("K1.12", kind))
        self.assertEqual(k1_verify.PHASES["recheck"], ("K1.12", "proof"))
        for name in ("unmarked", "oldvec", "markfirst", "anyrole", "noclear", "accrue"):
            step = "K1.12" if name in ("noclear", "accrue") else "K1.11"
            self.assertEqual(k1_verify.PHASES[name], (step, "mutation"))
            self.assertEqual(k1_verify.REACHED[name], ("CommitFiles", "CommitSamples"))
            self.assertEqual(k1_verify.ABSENT[name], ("CommitRuns", "HistoryRuns", "CommitPlaced"))
        for name in k1_verify.ABSENT.keys() - k1_slot.COMMIT_CONTROLS.keys():
            self.assertTrue(set(files) <= set(k1_verify.ABSENT[name]))

    def test_fresh_build_and_separate_recheck(self):
        tools = ["cache", "lean", "store"]
        direct = "0 loaded, 2 compiled: A B\n2 assumption reports as expected in 1 s\n"
        combined = ("2 with the functions of their direct report, 0 with more\n"
                    "2 reports over 83 variables in 1 s\n")

        def phase(name, log, args):
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp).resolve()
                (folder / "output.log").write_text(log)
                command = [sys.executable, "-I", "-B", *args]
                record = dict(step="K1.12", kind="proof", state="finished", argv=command, started=0, finished=1,
                              python=sys.version, exit_code=0, inputs={},
                              log_sha256=k1_verify.digest(folder / "output.log"))
                (folder / "trial.json").write_text(json.dumps(record))
                with patch.object(k1_verify, "trial", return_value=(0, folder)), redirect_stdout(io.StringIO()):
                    k1_verify.run_phase(name, tools, {}, fresh=name == "proof")

        proof = ["tools/proofs.py", *tools, "--fresh"]
        recheck = ["tools/k1_recheck.py", "cache", "lean"]
        phase("proof", direct, proof)
        phase("recheck", combined, recheck)
        with self.assertRaisesRegex(ValueError, "loaded proofs"):
            phase("proof", direct.replace("0 loaded", "1 loaded"), proof)
        for bad in (direct, combined.replace("83", "82"), combined.replace("2 reports", "1 reports")):
            with self.assertRaisesRegex(ValueError, "incomplete one-file"):
                phase("recheck", bad, recheck)

    def test_a_trial_may_differ_only_where_its_control_reaches(self):
        clean = dict.fromkeys(k1_verify.MODULES, "key object")
        broken = {name: found for name, found in clean.items() if name not in k1_verify.ABSENT["empty"]}
        changed = {name: found for name, found in clean.items() if name not in k1_verify.ABSENT["match"]}
        changed.update(Shared="new object", Handoff="new object")
        lane = {name: found for name, found in clean.items() if name not in k1_verify.ABSENT["lane"]}
        lane.update(SlotFiles="new object")
        retained = {name: found for name, found in clean.items() if name not in k1_verify.ABSENT["retained"]}
        retained.update(SwitchFiles="new object")
        accrue = {name: found for name, found in clean.items() if name not in k1_verify.ABSENT["accrue"]}
        accrue.update(CommitFiles="new object", CommitSamples="new object")
        k1_verify.compare({"proof": clean, "empty": broken, "match": changed, "lane": lane,
                           "retained": retained, "accrue": accrue, "restore": clean})
        for name, found, message in [
                ("empty", {**broken, "Address": "new object"}, "empty changed"),
                ("empty", {**broken, "Region": "key object"}, "empty left out"),
                ("empty", {"Address": "key object"}, "empty left out"),
                ("match", {**changed, "Handoff": "key object"}, "match changed"),
                ("lane", {**lane, "SlotFiles": "key object"}, "lane changed"),
                ("lane", {**lane, "Placed": "key object"}, "lane left out"),
                ("retained", {**retained, "SlotFiles": "new object"}, "retained changed"),
                ("retained", {**retained, "SwitchPlaced": "key object"}, "retained left out"),
                ("accrue", {**accrue, "SwitchFiles": "new object"}, "accrue changed"),
                ("accrue", {**accrue, "HistoryRuns": "key object"}, "accrue left out")]:
            with self.assertRaisesRegex(ValueError, message):
                k1_verify.compare({"proof": clean, name: found, "restore": clean})
        for found in (broken, {**clean, "Region": "key other"}):
            with self.assertRaisesRegex(ValueError, "restoration"):
                k1_verify.compare({"proof": clean, "restore": found})
        with self.assertRaisesRegex(ValueError, "expected other proofs"):
            k1_verify.compare({"proof": broken, "restore": broken})

    def test_a_name_may_not_be_used_twice(self):
        others = ["Record Extent := extent { start : N; size : N }.\nDefinition space : N := 0."]
        k1_verify.check_names(["Definition mine : N := 0.", "Lemma other : True."], others)
        for text in ("Record Mine := extent { a : N }.", "Record Mine := mine { size : N }.", "Lemma space : True.",
                     "Local Ltac space := idtac.", "Inductive mine :=\n  other (* one *)\n| (* two *) space (n : N). ",
                     "Inductive mine := space | other.", "Lemma N : True."):  # The others use N and do not declare it.
            with self.assertRaisesRegex(ValueError, "used before"):
                k1_verify.check_names([text], others)
        with self.assertRaisesRegex(ValueError, "used before"):
            k1_verify.check_names(["Definition mine : N := 0.", "Theorem mine : True."], others)


if __name__ == "__main__":
    unittest.main()
