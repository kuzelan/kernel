"""Synthetic K0.10 verifier controls. No compiler, toolchain or source mutation in these tests."""

from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k10_verify as verifier
from k10_verify import driver, k09_verify, universal
from k03_verify import sha
import test_k05_verify as k05_test
from test_k05_verify import ACTIVE, ALL, TYPES
from test_k06_verify import statements
from test_k07_verify import BASES
import test_k09_verify as k09_test

FULL = ("interrupts tracked_turns retires_tracked one_call paced_calls paces_serve follows timer_runs one_interrupt "
        "other_ends resumes_quiet repeated_entry quiet_finish linked_timer linked_traps timer_witness "
        "one_call_required one_delivery_required").split()
OTHER = {**dict.fromkeys(("moves_deadline", "does_branch", "does_jump"), ACTIVE[1:]),  # valid_reservation is absent
         **dict.fromkeys(("does_save_x5", "does_read_cause", "does_restore_x5", "does_read_return",
                          "does_write_return"), ["get_16_random_bits"])}
THEOREMS = {"Timer": ["timer_runs", "one_interrupt", "other_ends"],
            "Quiet": ["resumes_quiet", "repeated_entry", "quiet_finish"],
            "Runs": ["linked_timer", "linked_traps", "timer_witness"]}
OBLIGATIONS = ["one_call_required", "one_delivery_required", "linked_words_normal"]
PROOF = "    all: clear; vm_compute; reflexivity."
COUNTS = {"drop": "2" * 15, "early": "111" + "0" * 12}
LINKED = {None: b"Definition timer_first_entry := 1.\n", "drop": b"Definition timer_first_entry := 2.\n",
          "early": b"Definition timer_first_entry := 3.\n"}
CONTROLS = tuple(LINKED)
FIELDS = driver.FIELDS
AT = {name: FIELDS.index(name) for name in FIELDS}


def transcript(control=None, change=None, edit=lambda runs: runs):
    """The 30 runs as Rocq prints them. A change is (base, arrival, call, field, value)."""
    runs = []
    for b, pending in zip(BASES, (0, 128)):
        for k in range(15):
            calls = [list(row) for row in driver.predictions(control, b, pending, k)]
            if change and change[:2] == (b, k):
                _, _, call, field, value = change
                calls[call][AT[field]] = calls[call][AT[field]] ^ 1 if value is None else value
            runs.append([b, pending, k, *(value for call in calls for value in call)])
    lists = ["[" + ";\n         ".join(map(str, run)) + "]" for run in edit(runs)]
    return "     = [" + ";\n        ".join(lists) + "]\n     : list (list Z)\n"


class Program(unittest.TestCase):
    """The verifier's interpreter against the other tables of the specification."""

    def test_totals_and_traps(self):
        for control in CONTROLS:
            for k in range(15):
                writes, effects, timers, calls = {
                    None: (196, 3021, 1, 1),
                    "drop": (206, 3046, 1, 2) if k <= 13 else (188, 2929, 0, 2),
                    "early": (190, 3248, 1, 1) if k <= 2 else (179, 2616 if k <= 12 else 2612, 0, 1)}[control]
                for b, pending in zip(BASES, (0, 128)):
                    rows = driver.predictions(control, b, pending, k)
                    total = lambda name: sum(row[AT[name]] for row in rows)
                    kinds = [row[AT["result_kind"]] for row in rows]
                    self.assertEqual((total("writes") + 2, total("event_count") + total("tick_events"), kinds.count(3),
                                      kinds.count(1)),
                                     (writes, effects + (0 if not pending else -2 if k == 0 else 2), timers, calls))

    def test_normal_case(self):
        for k in range(15):
            b = BASES[1]
            rows = driver.predictions(None, b, 128, k)
            get = lambda call, name: rows[call][AT[name]]
            j = {0: 1, 1: 1, 2: 2, 13: 13, 14: 14}.get(k, 13)
            self.assertEqual([get(call, "result_kind") for call in range(22)].index(3), j)
            stores = [call for call, row in enumerate(rows) if row[AT["instbits"]] == 0x0052b023]
            self.assertEqual(stores, [j + 5])
            # Calls from the tick to the acknowledgement and to the return.
            bound = {0: (7, 9), 1: (6, 8), 2: (6, 8), 13: (6, 8), 14: (6, 8)}.get(k, (19 - k, 21 - k))
            self.assertEqual((j + 6 - k, j + 8 - k), bound)
            self.assertEqual([call for call in range(22) if get(call, "mip")], list(range(k, j + 6)))
            names = "pc_after privilege_after x5 x10 x11 mtimecmp mtime minstret mip".split()
            self.assertEqual([get(21, name) for name in names],
                             [b + 4108, 0, 42, 291, b + 4104, 0x2004000, 5, 19, 0])


class Observations(unittest.TestCase):
    def rejected(self, output, control, reason):
        with self.subTest(control=control, reason=reason), self.assertRaisesRegex(ValueError, reason):
            driver.witnesses("Runs", output, control)

    def test_every_field(self):
        for control in CONTROLS:
            self.assertEqual(len(driver.witnesses("Runs", transcript(control), control)), 30)
            for n, field in enumerate(FIELDS):
                base, arrival, call = BASES[n % 2], n % 15, 7 * n % 22
                self.rejected(transcript(control, (base, arrival, call, field, None)), control,
                              f"^base {base:#x} arrival {arrival} call {call} {field}: ")

    def test_specified_failures(self):
        timer = 0x8000000000000007
        for b in BASES:
            u = b + 4096
            for k, call, field, value in (
                (6, 20, "pc_after", u + 4), (6, 13, "mepc", u + 4), (6, 20, "x5", 0x2004000),  # wrong return or x5
                (6, 9, "x10", 290), (6, 20, "x10", 0),  # a wrong or lost answer
                (6, 21, "result_kind", 1), (6, 21, "mcause", 8),  # a second call
                (6, 13, "result_kind", 0), (6, 13, "mcause", 8),  # no delivery
                (6, 21, "result_kind", 3), (6, 7, "result_kind", 3), (6, 7, "mcause", timer),  # two, or a masked one
                (6, 5, "mip", 128), (6, 6, "mip", 0), (6, 18, "mip", 0), (6, 19, "mip", 128),  # each end of pending
                (6, 21, "mtimecmp", 0x2004001), (6, 10, "mtimecmp", 0x2004000), (6, 18, "mtimecmp", 5),
                (6, 21, "mtime", 6), (6, 13, "minstret", 13),  # a second tick, a counted entry
            ):
                self.rejected(transcript(None, (b, k, call, field, value)), None,
                              f"^base {b:#x} arrival {k} call {call} {field}: {value} != ")

    def test_missing_data_and_other_case(self):
        good = transcript()
        for bad, reason in (
            ("", "missing or unexpected witness"), (good + good, "missing or unexpected witness"),
            (transcript(edit=lambda runs: runs[:7] + runs[8:]), "missing or unexpected arrival"),
            (transcript(edit=lambda runs: [*runs[:7], runs[8], *runs[8:]]), "missing or unexpected arrival"),
            (transcript(edit=lambda runs: [*runs[:7], [], *runs[7:]]), "missing or unexpected arrival"),
            (transcript(edit=lambda runs: [runs[0][:-24], *runs[1:]]), "arrival 0: witness length"),
            (transcript("drop"), "^base 0x80000000 arrival 0 call 16 "),
            (transcript("early"), "^base 0x80000000 arrival 0 call 18 "),
        ):
            self.rejected(bad, None, reason)


def report(name):
    needs = ACTIVE if name in FULL else OTHER.get(name, [])
    axioms = "".join(f"{key} : {TYPES[key]}\n" for key in needs)
    return "Axioms:\n" + axioms if axioms else k09_verify.k05_verify.CLOSED + "\n"


def exported(module, names):
    text = ""
    for name in names:
        extra = ["plat_term_read"] if name == "linked_traps" else []  # a tactic left it there, as in K0.7
        needs = ACTIVE if name in FULL else OTHER.get(name, [])
        taken = ACTIVE if name == "paced" else [key for key in ALL if key in (*needs, *extra)]
        if taken:
            text += f"Arguments {name} ({' '.join(taken)})%_function_scope\n  mem s\n"
        text += f"Expands to: Constant Riscv.{module}.{name}\n"
    return text


def rejected(module, source, control):
    """What Rocq prints for the counts of a control, in the first or the second obligation."""
    lines = [n for n, line in enumerate(source.splitlines(), 1) if line == PROOF]
    wanted, found = ("[" + "; ".join(f"{n}%nat" for n in counts) + "]" for counts in ("1" * 15, COUNTS[control]))
    return (f'File "./{module}.v", line {lines[control == "early"]}, characters 28-39:\nError: Unable to unify\n '
            f'"{wanted}"\nwith\n "{found}".\n')


def outputs(files, control=None):
    """K0.9's synthetic outputs, with K0.10's stages and reports added."""
    closed = k09_verify.k05_verify.CLOSED + "\n"
    result = k09_test.outputs(files)
    result["timer_image"] = "rocq " + files["TimerFiles"].encode().hex() + "\n"
    rows = {name: statements(theorems) for name, theorems in THEOREMS.items()}
    rows["Runs"] = transcript(control) + rows["Runs"]
    result.update(k09_test.extend(files, result["Universal"], universal, rows, report, exported))
    result["Once"] = "".join(map(report, OBLIGATIONS)) + statements(OBLIGATIONS)
    result["UniversalOnce"] = exported("UniversalOnce", OBLIGATIONS) + closed * 3 + statements(OBLIGATIONS)
    if control:
        for module in ("Once", "UniversalOnce"):
            result[module] = rejected(module, files[module], control)
    return {stage: result[stage] for stage in driver.STAGES}


class Sources(unittest.TestCase):
    def test_one_instruction_controls(self):
        clean = driver.assembly(None)
        self.assertEqual(clean, (k09_verify.k05_verify.ROOT / "proof/k10/timer.s").read_text())
        for control, change in (("drop", ("    csrrw x0, mepc, x5", "    addi x0, x0, 0")),
                                ("early", ("    jal x0, restore", "    jal x0, timer"))):
            pairs = zip(clean.splitlines(), driver.assembly(control).splitlines(), strict=True)
            self.assertEqual([pair for pair in pairs if pair[0] != pair[1]], [change])
            # K0.9's file stays as it is, and no Rocq source depends on the case except through the linked bytes.
            assemblies = driver.assemblies(control)
            self.assertEqual(assemblies | k09_verify.driver.assemblies(None), assemblies)
        files = [driver.sources(k09_test.LINKED[None], data) for data in LINKED.values()]
        self.assertEqual({name for name in files[0] if len({each[name] for each in files}) > 1}, {"TimerFiles"})


class Trials(k09_test.TrialCase):
    verifier, outputs = verifier, staticmethod(outputs)
    linked = {control: (k09_test.LINKED[None], data) for control, data in LINKED.items()}
    dependent = {**k09_test.TrialCase.dependent, "Runs": "TimerFiles"}

    def test_universal_sources(self):
        files = self.files[None]
        prior = k09_verify.universal.generate(k05_test.MODEL, {name: files[name] for name in universal.PRIOR})
        for name in k09_verify.driver.RESTATED:
            self.assertEqual(files[name], prior[name])
        reports = re.findall(r"^Print Assumptions (\w+)\.", files["Universal"], re.M)
        self.assertEqual(reports, ["every_proof", *("witness_" + name for name in ALL)])
        once = files["Once"]
        self.assertIn(once[once.index("Theorem "):once.index("Print Assumptions")], files["UniversalOnce"])

    def test_named_rejection(self):
        for control, other in (("drop", "early"), ("early", "drop")):
            theorem = OBLIGATIONS[control == "early"]
            for module in driver.CONTROLS[control]:
                source = self.files[control][module]
                good = rejected(module, source, control)
                driver.rejection(control, module, source, 1, good)
                reason = f"{module}: expected only {theorem} rejection"
                for bad in ("", rejected(module, source, other), good.replace("; 1%nat]", "; 2%nat]"), good + good,
                            good.replace("%nat]\".", "%nat; 0%nat]\"."), good + "Stack overflow\n",
                            f'File "./{module}.v", line 1, characters 28-39:\nError: Timeout!\n'):
                    self.rejected(reason, driver.rejection, control, module, source, 1, bad)
                for status in (0, 2, 124, -9):
                    self.rejected(reason, driver.rejection, control, module, source, status, good)

    def test_outputs_and_assumptions(self):
        for control in CONTROLS:
            raw = outputs(self.files[control], control)
            self.semantics(control)
            for stage in ("Runs", "Universal"):
                bad = raw[stage].replace(transcript(control), transcript(control, (BASES[1], 3, 21, "x10", 1)))
                self.rejected("arrival 3 call 21 x10", self.semantics, control, **{stage: bad})
            for module, theorems in THEOREMS.items():
                for stage, name in ((stage, name) for stage in (module, "Universal") for name in theorems):
                    self.rejected(f"{stage}: missing {name}", self.semantics, control,
                                  **{stage: raw[stage].replace(statements([name]), "")})
            # K0.9's results are checked again in every case.
            for stage in ("Window", "Universal"):
                bad = raw[stage].replace(k09_test.transcript(), k09_test.transcript("permit"))
                self.rejected("call 4 instbits", self.semantics, control, **{stage: bad})
            bad = raw["Denied"].replace(statements(["denied_load_required"]), "")
            self.rejected("Denied: missing denied_load_required", self.semantics, control, Denied=bad)
            extra = raw["Timer"].replace("get_16_random_bits : ", "functional_extensionality_dep : ", 1)
            self.rejected("Timer/.*: unknown, duplicate or missing assumptions", self.semantics, control, Timer=extra)
            bad = raw["Universal"].replace("Arguments one_interrupt (valid_reservation ", "Arguments one_interrupt (")
            self.rejected("external not quantified: one_interrupt", self.semantics, control, Universal=bad)
        whole = self.files[None]["Universal"]
        self.files[None]["Universal"] = whole.replace("  existT _ (@eight_more);\n", "")
        self.assertNotEqual(self.files[None]["Universal"], whole)
        self.rejected("lemmas without a report", self.semantics, None)

    def test_trials_and_comparison(self):
        trials = {phase: self.trial(phase) for phase in verifier.PHASES if phase != "permit"}
        for phase, trial in trials.items():
            control = verifier.PHASES[phase][2]
            self.assertEqual(trial["case"], control or "normal")
            self.rejected("linked case is other", self.trial, phase, case="other")
            self.rejected("compiled input differs from Lean extraction", self.trial, phase, linked=b"other")
            for old, new, reason in (("trial seconds=", "Error: unrelated\ntrial seconds=", "unrelated errors"),
                                     ("\nTrack exit=0", "\nTrack exit=124", "Track: unexpected exit 124"),
                                     (" proof/k09/window.s\n", " proof/k09/other.s\n", "wrong pinned or generated")):
                self.rejected(reason, self.trial, phase, edit=lambda log: log.replace(old, new, 1))
        # K0.9's control, from K0.9's own tests, in the same place among the phases.
        permit = k09_test.Trials()
        permit.setUp()
        self.addCleanup(permit.doCleanups)
        permit.tmp, permit.cache, permit.lean = self.tmp, self.cache, self.lean
        trials["permit"] = permit.trial("permit")
        verifier.compare_all(trials)
        for phase, name, reason in (("drop", "build/k10/Track.vo", "unexpected mutation"),
                                    ("early", "build/k10/Runs.v", "unexpected mutation"),
                                    ("early", "build/k09/Window.vo", "unexpected mutation"),
                                    ("permit", "build/k09/Program.vo", "unexpected permit"),
                                    ("permit", "build/k07/Round.vo", "unexpected permit"),
                                    ("restore", "build/k10/Runs.vo", "restore changed")):
            changed = trials[phase] | {"identities": trials[phase]["identities"] | {name: "0" * 64}}
            self.rejected(reason, verifier.compare_all, trials | {phase: changed})
        for phase, change, reason in (
            ("restore", {"observations": trials["early"]["observations"]}, "restore changed observations"),
            ("early", {"prior_artifacts": {}}, "early changed K0.9's files"),
            ("drop", {"candidate_sha256": "other"}, "changed candidate_sha256"),
            ("permit", {"candidate_sha256": "other"}, "permit changed candidate_sha256"),
            ("permit", {"artifacts": trials["proof"]["prior_artifacts"]["image"]}, "unexpected image artifacts"),
            ("permit", {"stages": [stage for stage in trials["permit"]["stages"] if stage["name"] != "Access"]},
             "unexpected permit transcripts"),
            ("permit", {"workdir": trials["drop"]["workdir"]}, "reused trial copy"),
        ):
            self.rejected(reason, verifier.compare_all, trials | {phase: trials[phase] | change})


class Evidence(unittest.TestCase):
    def test_fixed_inputs(self):
        root = k09_verify.k05_verify.ROOT
        inputs = {name: [k09_verify.digest(root / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        for name in verifier.PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed pinned input: " + name):
                verifier.check_inputs(inputs | {name: [sha(b"changed"), 420]})
        for name in ("tools/k10.py", "evidence/K0.10.md"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing checkpoint inputs"):
                verifier.check_inputs({key: value for key, value in inputs.items() if key != name})


if __name__ == "__main__":
    unittest.main()
