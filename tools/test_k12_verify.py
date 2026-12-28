"""Synthetic K0.12 verifier controls. No compiler, toolchain or source mutation in these tests."""

from pathlib import Path
import re
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k12_verify as verifier
from k12_verify import driver, k07_verify, k09_verify, k10_verify, universal
from k03_verify import sha
import test_k05_verify as k05_test
from test_k05_verify import ACTIVE, ALL, TYPES
from test_k06_verify import statements
from test_k07_verify import BASES
import test_k09_verify as k09_test
import test_k10_verify as k10_test

CONTROLS = (None, "width", "vector")
FIELDS, WIDTH = driver.FIELDS, len(driver.FIELDS)
CLOSED = k09_verify.k05_verify.CLOSED + "\n"
ROWS = [*driver.RELATIVE, *driver.ABSOLUTE]
REJECTED = {"width": ('  - vm_compute. clear. reflexivity.', 23, 'Unable to unify "[]" with "[12291]".'),
            "vector": ("    clear. unfold other_vector. reflexivity.", 32,
                       'In environment\nt : Z\nUnable to unify "Z_to_bv 64 t" with\n "Z_to_bv 64 (t + 4)".')}


def transcript(control=None, edit=lambda rows: rows):
    """The 152 loads as Rocq prints them."""
    rows = edit([list(row) for row in driver.predictions(control)])
    return ("     = [" + ";\n        ".join("[" + "; ".join(map(str, row)) + "]" for row in rows)
            + "]\n     : list (list Z)\n")


def place(base, second, *case):
    """Where a load of the specification's table is printed."""
    return 76 * BASES.index(base) + 38 * second + ROWS.index(case)


class Predictions(unittest.TestCase):
    """The driver's arithmetic against examples computed by hand from the specification."""

    def test_examples(self):
        for b, second in ((b, second) for b in BASES for second in (0, 1)):
            u, rows = b + 4096, driver.predictions(None)
            get = lambda *case: rows[place(b, second, *case)]
            at = lambda name: FIELDS.index(name)
            split = get(3, 10, 5, 4096, -3)  # LD at U+4093: three single bytes, then the first address above
            self.assertEqual(split[at("mtval")], u + 4096)
            self.assertEqual([split[WIDTH + i] for i in (0, 3, 6)], [u + 4093, u + 4094, u + 4095])
            self.assertEqual((split[at("writes")], split[at("event_count")]), (18, 196 - 2 * second))
            whole = get(3, 10, 5, 4096, -8)
            self.assertEqual((whole[at("result_kind")], whole[at("pc")], len(whole)), (0, u + 4, WIDTH + 3))
            self.assertEqual((whole[at("writes")], whole[at("event_count")]), (7, 77 - 2 * second))
            pair = get(3, 10, 5, 256, 6)  # LD at U+262: four aligned halves
            self.assertEqual([pair[WIDTH + i] for i in range(12) if i % 3 == 1], [2] * 4)
            for case, blamed in (((3, 10, 5, 0, -4), u - 4), ((3, 10, 5, 2**64 - 8, 16), 8), ((3, 10, 5, 0, 0), 0),
                                 ((3, 10, 5, 0x200bff8, 0), 0x200bff8), ((3, 10, 5, 4096, 0), u + 4096)):
                row = get(*case)
                self.assertEqual((row[at("mcause")], row[at("mtval")], len(row)), (5, blamed, WIDTH))
            byte, unsigned = get(0, 10, 5, 256, 0), get(4, 10, 5, 256, 0)
            self.assertEqual(byte[at("rd")], unsigned[at("rd")] + 2**64 - 256)
            self.assertEqual((get(2, 0, 5, 256, 0)[at("rd")], get(2, 0, 5, 256, 0)[at("writes")]), (0, 6))


class Observations(unittest.TestCase):
    def rejected(self, output, control, reason):
        with self.subTest(control=control, reason=reason), self.assertRaisesRegex(ValueError, reason):
            driver.shape(control).witnesses("Witness", output, control)

    def test_every_field(self):
        for control in CONTROLS:
            self.assertEqual(len(driver.shape(control).witnesses("Witness", transcript(control), control)), 152)
            for n in range(152):
                field = n % WIDTH

                def edit(rows):
                    rows[n][field] ^= 1
                    return rows
                self.rejected(transcript(control, edit), control, f"^load {n} {FIELDS[field]}: ")

    def test_specified_failures(self):
        for base, second in ((base, second) for base in BASES for second in (0, 1)):
            late = place(base, second, 3, 10, 5, 4096, -3)
            early, split = place(base, second, 3, 10, 5, 0, -4), place(base, second, 3, 10, 5, 256, 4)
            end = base + 8192

            def put(n, name, value):
                def edit(rows):
                    rows[n][FIELDS.index(name)] = value
                    return rows
                return edit

            def reads(n, change):
                return lambda rows: [row[:WIDTH] + change(row[WIDTH:]) if i == n else row for i, row in enumerate(rows)]
            for edit, reason in (
                (put(late, "mtval", end - 3), f"load {late} mtval"),  # the address of the load, not of the part
                (put(early, "mtval", base + 4096), f"load {early} mtval"),
                (put(late, "rd", 11), f"load {late} rd"),  # a changed destination register
                (put(split, "rd", 0), f"load {split} rd"),
                (put(late, "result_kind", 0), f"load {late} result_kind"),
                (reads(late, lambda r: r[:-3]), f"load {late} reads"),  # a missing read
                (reads(late, lambda r: r + [end, 1, 0]), f"load {late} reads"),  # an additional one
                (reads(early, lambda r: [base + 4092, 4, 0]), f"load {early} reads"),
                (reads(split, lambda r: r[:1] + [8] + r[2:]), f"load {split} reads"),  # a wrong piece size
                (reads(split, lambda r: r[3:] + r[:3]), f"load {split} reads"),  # highest address first
                (lambda rows: [[] if i == early else row for i, row in enumerate(rows)], f"load {early} reads"),
                (lambda rows: [row[:-1] if i == early else row for i, row in enumerate(rows)], f"load {early} reads"),
                (lambda rows: rows[:7] + rows[8:], "missing or unexpected load"),
                (lambda rows: [*rows[:7], *rows[6:]], "missing or unexpected load"),
            ):
                self.rejected(transcript(None, edit), None, reason)
        first = place(BASES[0], 1, 3, 10, 5, 4096, -7)
        self.rejected(transcript("vector"), None, f"^load {first} pc: ")
        self.rejected(transcript(None), "vector", f"^load {first} pc: ")
        self.rejected("", None, "missing or unexpected witness")
        self.rejected(transcript() * 2, None, "missing or unexpected witness")


NEEDS = {name: [key for key in ALL if key in found] for name, found in verifier.step(None).dependencies(ACTIVE).items()}


def needs(name):
    return NEEDS.get(name, [])


def report(name):
    axioms = "".join(f"{key} : {TYPES[key]}\n" for key in needs(name))
    return "Axioms:\n" + axioms if axioms else CLOSED


def exported(module, names):
    bound, text = universal.bindings(TYPES, False), ""
    for name in names:
        taken = bound.get(name) or needs(name)
        if taken:
            text += f"Arguments {name} ({' '.join(taken)})%_function_scope\n  mem s\n"
        text += f"Expands to: Constant Riscv.{module}.{name}\n"
    return text


def rejected(module, source, control):
    proof, start, message = REJECTED[control]
    line = source.splitlines().index(proof) + 1
    return f'File "./{module}.v", line {line}, characters {start}-{start + 11}:\nError: {message}\n'


def outputs(files, control=None):
    """The synthetic outputs of K0.9 or K0.10, with K0.12's stages and reports added."""
    result = (k09_test if control else k10_test).outputs(files)
    rows = {name: statements(theorems) for name, theorems in driver.THEOREMS.items()}
    rows["Witness"] = transcript(control) + rows["Witness"]
    result.update(k09_test.extend(files, result["Universal"], universal, rows, report, exported))
    for module, theorems in driver.OBLIGATIONS.items():
        text = {name: rejected(name, files[name], control) for name in (module, "Universal" + module)
                if name in driver.CONTROLS.get(control, ())}
        result[module] = "".join(map(report, theorems)) + statements(theorems)
        result["Universal" + module] = exported("Universal" + module, theorems) + CLOSED + statements(theorems)
        result.update(text)
    return {stage: result[stage] for stage in driver.shape(control).STAGES}


class Case(k09_test.TrialCase):
    """Trials of one case. The clean one contains K0.10 and the controls do not."""
    outputs = staticmethod(outputs)
    # Pair and what imports it see both changed lines, as Universal does.
    dependent = {"Window": "LoadFiles", "Runs": "TimerFiles", "Compare": "Table", "Partition": "Table",
                 "OneLoad": "Table", "Pair": "Universal", "Witness": "Universal", "Matched": "Universal"}

    def trial(self, phase, **options):
        with patch.dict(k09_test.PHASES, verifier.PHASES):
            return super().trial(phase, **options)


def start(test, control):
    case = Case()
    case.verifier = verifier.step(control)
    case.linked = {control: (k09_test.LINKED[None], *(() if control else [k10_test.LINKED[None]]))}
    case.setUp()
    test.addCleanup(case.doCleanups)
    return case


def all_trials(test):
    """All phases. K0.11's own tests cover the content of its three."""
    lean = dict(candidate_sha256="same", packet_sha256="p", earlier="e", axioms={}, stages=[{"sha256": "o"}])
    trials = {phase: lean | {"workdir": phase, "identities": {"Checked": phase == "match"}}
              for phase, (step, _, _) in verifier.PHASES.items() if step == "K0.11"}
    cases = {control: start(test, control) for control in CONTROLS}
    for phase, (step, _, control) in verifier.PHASES.items():
        if step == "K0.12":
            case = cases[control]
            case.tmp, case.cache, case.lean = (getattr(cases[None], name) for name in ("tmp", "cache", "lean"))
            trials[phase] = case.trial(phase)
    return cases, trials


class Sources(unittest.TestCase):
    def test_one_line_controls(self):
        linked = [k09_test.LINKED[None]]
        clean = driver.shape(None).sources(*linked, k10_test.LINKED[None])
        for control, (module, old, new) in driver.CHANGES.items():
            changed = driver.shape(control).sources(*linked)
            self.assertEqual({name for name in changed if changed[name] != clean[name]}, {module})
            self.assertEqual(changed[module], clean[module].replace(old, new))
            self.assertEqual(clean.keys() - changed.keys(), {*k10_verify.universal.MODULES, "Once"})
        for control in CONTROLS:
            self.assertEqual(driver.shape(control).assemblies(control),
                             (k09_verify if control else k10_verify).driver.assemblies(None))

    def test_universal_sources(self):
        files = start(self, None).files[None]
        prior = k10_verify.universal.generate(k05_test.MODEL,
                                              {name: files[name] for name in driver.shape(None).MODULES
                                               if name not in (*universal.MODULES, *universal.FIXED)})
        for name in k10_verify.driver.RESTATED:
            self.assertEqual(files[name], prior[name])
        reports = re.findall(r"^Print Assumptions (\w+)\.", files["Universal"], re.M)
        self.assertEqual(reports, ["every_proof", *("witness_" + name for name in ALL)])
        for name in universal.FIXED:
            fixed = files[name]
            self.assertIn(fixed[fixed.index("Theorem "):fixed.index("Print Assumptions")], files["Universal" + name])


class Trials(unittest.TestCase):
    def refused(self, reason, call, *args, **options):
        with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
            call(*args, **options)

    def test_named_rejection(self):
        for control, other in (("width", "vector"), ("vector", "width")):
            files, theorem = start(self, control).files[control], driver.OBLIGATIONS[driver.CONTROLS[control][0]][0]
            for module in driver.CONTROLS[control]:
                source, reason = files[module], f"{module}: expected only {theorem} rejection"
                good = rejected(module, source, control)
                driver.rejection(control, module, source, 1, good)
                message = REJECTED[control][2]
                for bad in ("", good + good, good + "Stack overflow\n", good.replace(message, "Timeout!"),
                            good.replace(message, REJECTED[other][2]), good.replace("line ", "line 1"),
                            good.replace("12291", "12291; 24579").replace("t + 4", "t + 8")):
                    self.refused(reason, driver.rejection, control, module, source, 1, bad)
                for status in (0, 2, 124, -9):
                    self.refused(reason, driver.rejection, control, module, source, status, good)

    def test_outputs_and_assumptions(self):
        for control in CONTROLS:
            case = start(self, control)
            raw = outputs(case.files[control], control)
            case.semantics(control)

            def edit(rows):
                rows[60][FIELDS.index("mtval")] += 4
                return rows
            for stage in ("Witness", "Universal"):
                bad = raw[stage].replace(transcript(control), transcript(control, edit))
                self.refused("^load 60 mtval", case.semantics, control, **{stage: bad})
            for module, theorems in driver.THEOREMS.items():
                for stage, name in ((stage, name) for stage in (module, "Universal") for name in theorems):
                    self.refused(f"{stage}: missing {name}", case.semantics, control,
                                 **{stage: raw[stage].replace(statements([name]), "")})
            # The earlier results are checked again in every case.
            for stage in ("Window", "Universal"):
                bad = raw[stage].replace(k09_test.transcript(), k09_test.transcript("permit"))
                self.refused("call 4 instbits", case.semantics, control, **{stage: bad})
            extra = raw["OneLoad"].replace("get_16_random_bits : ", "functional_extensionality_dep : ", 1)
            self.refused("OneLoad/.*: unknown, duplicate or missing assumptions", case.semantics, control,
                         OneLoad=extra)
            bad = raw["Universal"].replace("Arguments load_pair (valid_reservation ", "Arguments load_pair (")
            self.refused("wrong binding: load_pair|external not quantified: load_pair", case.semantics, control,
                         Universal=bad)
            whole = case.files[control]["Universal"]
            case.files[control]["Universal"] = whole.replace("  existT _ (@decodes_load);\n", "")
            self.assertNotEqual(case.files[control]["Universal"], whole)
            self.refused("lemmas without a report", case.semantics, control)

    def test_trials_and_comparison(self):
        cases, trials = all_trials(self)
        for phase in ("proof", "width", "vector", "restore"):
            case = cases[verifier.PHASES[phase][2]]
            for old, new, reason in (
                ("trial seconds=", "Error: unrelated\ntrial seconds=", "unrelated errors"),
                ("\nPartition exit=0", "\nPartition exit=124", "Partition: unexpected exit 124"),
                (" build/k12/Supply.v\n", " build/k12/Other.v\n", "wrong pinned or generated"),
                ("trial seconds=1.12", "trial seconds=1800.0", "over-budget resource report"),
                ("peak_rss_bytes=10 ", "peak_rss_bytes=8589934592 ", "over-budget resource report"),
                ("sampled_storage_kib=100", "sampled_storage_kib=20971520", "over-budget resource report"),
            ):
                self.refused(reason, case.trial, phase, edit=lambda log: log.replace(old, new, 1))
        verifier.compare_all(trials)
        proof = driver.PROOF
        for phase, name, reason in (("width", f"{proof}/Supply.vo", "unexpected width"),
                                    ("width", f"{proof}/Pair.v", "unexpected width"),
                                    ("vector", f"{proof}/Compare.vo", "unexpected vector"),
                                    ("vector", "build/k09/Window.vo", "unexpected vector"),
                                    ("restore", f"{proof}/Pair.vo", "restore changed identities"),
                                    ("definitions-restore", "Checked", "restore differs from the clean trial")):
            changed = trials[phase] | {"identities": trials[phase]["identities"] | {name: "0" * 64}}
            self.refused(reason, verifier.compare_all, trials | {phase: changed})
        for phase, change, reason in (
            ("restore", {"observations": trials["vector"]["observations"]}, "restore changed observations"),
            ("width", {"candidate_sha256": "other"}, "changed candidate_sha256"),
            ("definitions", {"candidate_sha256": "other"}, "changed candidate_sha256"),
            ("vector", {"packet_sha256": "other"}, "changed packet_sha256"),
            ("vector", {"artifacts": {}}, "vector changed K0.9's files"),
            ("vector", {"stages": [stage for stage in trials["vector"]["stages"] if stage["name"] != "Pair"]},
             "unexpected vector transcripts"),
            ("width", {"direct_reports": trials["width"]["direct_reports"] | {"decodes": ["x"]}},
             "width changed direct_reports"),
            ("vector", {"workdir": trials["proof"]["workdir"]}, "reused trial copy"),
        ):
            self.refused(reason, verifier.compare_all, trials | {phase: trials[phase] | change})


class Sequence(unittest.TestCase):
    """The whole checkpoint with synthetic trials, so that nothing after the last trial is run there first."""

    def run_all(self, seconds, late=None):
        clock, deadlines, summary = [0.0], {}, {}
        _, trials = all_trials(self)

        def run_phase(argv, archive, kind, inputs, tmp, roots, deadline, result, check, step):
            phase = archive.name
            wanted, wanted_kind, control = verifier.PHASES[phase]
            self.assertEqual((step, kind), (wanted, wanted_kind))
            options = ["--control", control] if control else []
            self.assertEqual(argv, [verifier.TRIALS[step], "cache", "lean", *options])
            deadlines[phase] = deadline
            clock[0] += seconds
            if phase == late:
                raise ValueError(phase + " wall limit")
            result.update(trials[phase])

        def auxiliary(run, name, argv, tmp, summary):
            if name.startswith("impact"):
                return subprocess.run(argv, capture_output=True, text=True, check=True).stdout
            return {"pins": "K0.3 cache verified: 41 pins, SHA-256 "
                            "5a5d58f9ab0cbe148ee8b770747c26470f98d03db288199ddfddf97a952281ca\n",
                    "check": "test_k11_verify.A test_k12_verify.B\nOK\n"}.get(
                        name, "proof zero count=1 total_seconds=1\nmutation nonzero count=2 total_seconds=1\n"
                              "restore zero count=1 total_seconds=1\n")
        stand_ins = dict(run_phase=run_phase, auxiliary=auxiliary, private=lambda run: None, save=lambda *_: None,
                         snapshot=lambda _: {}, candidate=lambda _: "same", disk_usage=lambda _: 1,
                         storage_roots=lambda roots: roots, time=SimpleNamespace(monotonic=lambda: clock[0]))
        with patch.multiple(k07_verify, **stand_ins), patch.object(verifier, "preflight", return_value={}):
            try:
                k07_verify.sequence(verifier, (Path("cache"), Path("lean")), Path("run"), tuple(verifier.PHASES),
                                    summary)
            finally:
                self.summary, self.deadlines = summary, deadlines

    def test_all_phases(self):
        self.run_all(700)
        self.assertEqual(self.summary["change_through_restore_seconds"], 3500)
        self.assertEqual(list(self.deadlines.values()), [float("inf")] * 2 + [1400 + 3600] * 5)
        self.assertEqual(list(self.summary["trials"]), list(verifier.PHASES))

    def test_exceeded_window(self):
        with self.assertRaisesRegex(ValueError, "mutation through restore wall limit"):
            self.run_all(720)
        self.assertEqual(self.summary["change_through_restore_seconds"], 3600)
        with self.assertRaisesRegex(ValueError, "vector wall limit"):
            self.run_all(1300, "vector")
        self.assertEqual(self.summary["change_through_restore_seconds"], 3900)


class Evidence(unittest.TestCase):
    def test_fixed_inputs(self):
        root = k09_verify.k05_verify.ROOT
        inputs = {name: [k09_verify.digest(root / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        for name in verifier.PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed pinned input: " + name):
                verifier.check_inputs(inputs | {name: [sha(b"changed"), 420]})
        for name in ("tools/k12.py", "evidence/K0.12.md"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing checkpoint inputs"):
                verifier.check_inputs({key: value for key, value in inputs.items() if key != name})


if __name__ == "__main__":
    unittest.main()
