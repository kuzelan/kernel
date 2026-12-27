"""Synthetic K0.9 verifier controls. No compiler, toolchain or source mutation in these tests."""

from itertools import product
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k09_verify as verifier
from k09_verify import driver, k05_externs, k09_image, universal
from k03_verify import sha
import test_k05_verify as k05_test
from test_k05_verify import ACTIVE, ALL, MODEL, RESOURCE_LOG, SAMPLES, TYPES
from test_k06_verify import statements
import test_k07_verify as k07_test
from test_k07_verify import BASES

FULL = ("opens_at called_serves turns_at stage_turns stage_retires turns_serve setup_turns load_turn program_turns "
        "load_outcome linked_outcomes linked_load load_witness denied_load_required").split()
OTHER = {"fetch_serves": ["plat_term_write"],
         **dict.fromkeys(("acts", "load_allowed", "load_denied"), ACTIVE[1:]),  # valid_reservation is absent
         **dict.fromkeys(("does_write_address", "does_write_rights", "does_read_address", "does_read_rights"),
                         ["get_16_random_bits"])}
THEOREMS = ["installed_access", "load_outcome", "linked_outcomes", "linked_load", "load_witness"]
OBLIGATIONS = ["denied_load_required", "linked_word_denies"]
PROOF = "  all: split; [clear; vm_compute; reflexivity |]."
REJECTED = 'File "./{}.v", line {}, characters 34-45:\nError: Unable to unify "[]" with "[1611520634]".\n'
LINKED = {False: b"Definition load_first_entry := 1.\n", True: b"Definition load_first_entry := 2.\n"}
FIELDS = driver.FIELDS


def transcript(permit=False, change=None):
    """Four rows as Rocq prints them. A change is (base, pending, call, field, value)."""
    text = ""
    on, off, old = 8589934720, 8589934592, 9223372036854775815
    for pending in (0, 128):
        rows = []
        for b in BASES:
            u = b + 4096
            w, r = u // 4 + 511, 29 if permit else 28
            calls = [
                [b, 3, 4759, 0, b+4, b+4, 3, u, 6, 7, 10, 28, 0, 0, 0, 128, off, old, u, 1, 0, 0, 7, 1, 0,
                 134 if pending else 136],
                [b+4, 3, 2282131, 0, b+8, b+8, 3, u // 4, 6, 7, 10, 28, 0, 0, 1, 128, off, old, u, 1, 0, 0, 7, 1, 0, 134],
                [b+8, 3, 535986835, 0, b+12, b+12, 3, w, 6, 7, 10, 28, 0, 0, 2, 128, off, old, u, 1, 0, 0, 7, 1, 0, 134],
                [b+12, 3, 990023795, 0, b+16, b+16, 3, w, 6, 7, 10, 28, 0, w, 3, 128, off, old, u, 1, 0, 0, 7, 1, 0, 142],
                [b+16, 3, 30409491 if permit else 29360915, 0, b+20, b+20, 3, w, r, 7, 10, 28, 0, w, 4, 128, off, old, u, 1,
                 0, 0, 7, 1, 0, 133],
                [b+20, 3, 973279347, 0, b+24, b+24, 3, w, r, 7, 10, 28, r, w, 5, 128, off, old, u, 1, 0, 0, 14, 1, 0, 167],
                [b+24, 3, 989864947, 0, b+28, b+28, 3, w, r, w, 10, 28, r, w, 6, 128, off, old, u, 1, 0, 0, 7, 1, 0, 137],
                [b+28, 3, 973090419, 0, b+32, b+32, 3, w, r, w, 10, r, r, w, 7, 128, off, old, u, 1, 0, 0, 7, 1, 0, 143],
                [b+32, 3, 807403635, 0, u, u, 0, w, r, w, 10, r, r, w, 8, 128, on, old, u, 1, 0, 0, 13, 1, 0, 156],
                [u, 0, 663, 0, u+4, u+4, 0, u, r, w, 10, r, r, w, 9, 128, on, old, u, 1, 0, 0, 7, 1, 0, 58],
                [u+4, 0, 8561923, 0, u+8, u+8, 0, u, r, w, 1611520634, r, r, w, 10, 128, on, old, u, 1,
                 0, 0, 7, 2, 1611520634, 75] if permit else
                [u+4, 0, 8561923, 1, b+36, b+36, 3, u, r, w, 10, r, r, w, 9, 128, off, 5, u+4, u+8, 0, 0, 18, 1, 0, 101],
            ]
            if change and change[:2] == (b, pending):
                _, _, index, field, value = change
                column = FIELDS.index(field)
                calls[index][column] = calls[index][column] ^ 1 if value is None else value
            rows.append("[" + ";\n         ".join(map(str, [b, pending, *(v for c in calls for v in c)])) + "]")
        text += "     = [" + ";\n        ".join(rows) + "]\n     : list (list Z)\n"
    return text


class Observations(unittest.TestCase):
    def rejected(self, output, permit, reason):
        with self.subTest(permit=permit, reason=reason), self.assertRaisesRegex(ValueError, reason):
            driver.witnesses("Window", output, permit)

    def test_every_field(self):
        for permit in (False, True):
            self.assertEqual(len(driver.witnesses("Window", transcript(permit), permit)), 4)
            for base, pending, call, field in product(BASES, (0, 128), range(11), FIELDS):
                self.rejected(transcript(permit, (base, pending, call, field, None)), permit,
                              f"^base {base:#x} mip {pending} call {call} {field}: ")

    def test_specified_failures(self):
        for base, pending in product(BASES, (0, 128)):
            user = base + 4096
            for index, field, value in (
                (10, "x10", 0), (10, "x10", 1611520634),  # changed result register
                (10, "mcause", 7), (10, "mcause", 13),  # a store or a page fault
                (10, "mepc", user), (10, "mepc", user + 8), (10, "mtval", user + 4), (10, "mtval", 0),
                (10, "minstret", 10),  # counted load
                (10, "bus_reads", 2), (10, "loaded", 1611520634),  # the load reached the bus
                (6, "x7", 0), (7, "x28", 29), (7, "x28", 0),  # wrong value read back
                (5, "pmpcfg0", 0), (3, "pmpaddr0", 0), (10, "pc_after", user + 8), (10, "privilege_after", 0),
            ):
                self.rejected(transcript(False, (base, pending, index, field, value)), False,
                              f"^base {base:#x} mip {pending} call {index} {field}: {value} != ")
            for index, field, value in ((10, "x10", 10), (10, "result_kind", 1), (10, "bus_reads", 1), (10, "minstret", 9),
                                        (10, "mcause", 5), (4, "instbits", 29360915)):
                self.rejected(transcript(True, (base, pending, index, field, value)), True,
                              f"^base {base:#x} mip {pending} call {index} {field}: {value} != ")

    def test_missing_data_and_other_case(self):
        for permit in (False, True):
            good = transcript(permit)
            for bad, reason in (
                ("", "missing or unexpected witness"), (good + good, "missing or unexpected witness"),
                (re.sub(r"(;\n         \d+){26}\];", "];", good, count=1), "witness length"),  # a missing call
                (transcript(not permit), "^base 0x80000000 mip 0 call 4 instbits: "),
            ):
                self.rejected(bad, permit, reason)


def needs(name):
    return ACTIVE if name in FULL else OTHER.get(name, [])


def report(name):
    axioms = "".join(f"{key} : {TYPES[key]}\n" for key in needs(name))
    return "Axioms:\n" + axioms if axioms else verifier.k05_verify.CLOSED + "\n"


def exported(module, names):
    text = ""
    for name in names:
        extra = ["plat_term_read"] if name == "linked_load" else []  # a tactic left it there, as in K0.7
        taken = ACTIVE if name == "calls" else [key for key in ALL if key in (*needs(name), *extra)]
        if taken:
            text += f"Arguments {name} ({' '.join(taken)})%_function_scope\n  mem s\n"
        text += f"Expands to: Constant Riscv.{module}.{name}\n"
    return text


def outputs(files, control=None):
    """K0.7's synthetic outputs, with K0.9's stages and reports added."""
    closed, permit = verifier.k05_verify.CLOSED + "\n", control == "permit"
    result = k07_test.outputs(files | {"Observed": ""})
    result["image"] = "rocq " + files["LoadFiles"].encode().hex() + "\n"
    names = {module: k05_externs.reports(files[module]) for module in universal.MODULES}
    rows = transcript(permit) + statements(THEOREMS)
    for module in names:
        result[module] = "".join(map(report, names[module]))
    result["Window"] = rows + result["Window"]
    proofs = [name for module in universal.MODULES for name in names[module]]
    text = result["Universal"]
    start = re.search(r"^(Arguments|Expands to)", text, re.M).start()
    end = text.index(closed)
    result["Universal"] = (text[:start] + rows + text[start:end] + exported("Universal", [*universal.EXPORTS, *proofs])
                           + closed * (1 + len(ALL)) + text[end:].replace(closed, ""))
    result["Denied"] = "".join(map(report, OBLIGATIONS)) + statements(OBLIGATIONS)
    result["UniversalDenied"] = exported("UniversalDenied", OBLIGATIONS) + closed * 2 + statements(OBLIGATIONS)
    if permit:
        for module in ("Denied", "UniversalDenied"):
            result[module] = REJECTED.format(module, files[module].splitlines().index(PROOF) + 1)
    return {stage: result[stage] for stage in driver.STAGES}


def artifact_log(cache, files, control):
    ids = {"proof/k09/window.s": sha(driver.assembly(control == "permit").encode())}
    for name, source in files.items():
        path = str(driver.folder(name) / name) + ".v"
        ids[path] = sha(source.encode())
        if name not in driver.CONTROLS.get(control, ()):
            # These have the same source in both cases. Their objects also depend on LoadFiles.
            dependent = ("Window", "UniversalCheck", "UniversalRequired", "UniversalResumed")
            linked = files["LoadFiles"] if name in dependent else ""
            ids[path + "o"] = (verifier.k03.CONFIG_VO if name == "Config" else
                               sha(("object" + source + linked).encode()))
    return k05_test.artifact_log(cache, {}, False) + "".join(f"{pin} {name}\n" for name, pin in ids.items())


class Sources(unittest.TestCase):
    def test_one_line_control(self):
        clean, changed = driver.assembly(False), driver.assembly(True)
        self.assertEqual(clean, (verifier.k05_verify.ROOT / "proof/k09/window.s").read_text())
        pairs = zip(clean.splitlines(), changed.splitlines(), strict=True)
        self.assertEqual([p for p in pairs if p[0] != p[1]], [("    addi x6, x0, 0x1c", "    addi x6, x0, 0x1d")])
        # No Rocq source depends on the case except through the linked bytes.
        self.assertEqual({k for k, v in driver.sources(LINKED[False]).items()
                          if v != driver.sources(LINKED[True])[k]}, {"LoadFiles"})

    @patch.object(k05_externs, "MODEL", sha(MODEL))
    def test_universal_arguments(self):
        files = driver.sources(LINKED[False])
        generated = universal.generate(MODEL, files)
        body, after = generated["Universal"].split("End K05Externals.\n")
        self.assertFalse(re.search(r"^Axiom |^Print Assumptions |K\d\d Require", body, re.M))
        self.assertIn(files["Fault"][files["Fault"].index("(* A load address"):].partition("Print Assumptions")[0], body)
        reports = re.findall(r"^Print Assumptions (\w+)\.", after, re.M)
        direct = [n for m in verifier.MODULES if m not in ("Check", "Required", "Resumed", "Denied")
                  for n in k05_externs.reports(files[m])]
        self.assertEqual(reports, ["every_proof", *("witness_" + name for name in ALL)])
        self.assertEqual(re.findall(r"^  existT _ \(@(\w+)\)(?:;|\]\.)$", after, re.M), direct)
        # The earlier obligations are generated as before.
        prior = universal.k07.generate(MODEL, {name: files[name] for name in universal.PRIOR})
        for name in ("UniversalCheck", "UniversalRequired", "UniversalResumed"):
            self.assertEqual(generated[name], prior[name])
        control = generated["UniversalDenied"]
        self.assertEqual(re.findall(r"^Variable (\w+) : (\w+)\.", control, re.M), 
                         [(name, TYPES[name]) for name in ALL if name in ACTIVE or name == "plat_term_read"])
        self.assertNotIn("witness_", control)
        denied = files["Denied"]
        self.assertIn(denied[denied.index("Theorem "):denied.index("Print Assumptions")], control)


class Trials(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.tmp = Path(directory.name)
        self.cache, self.lean = self.tmp / "cache", self.tmp / "lean"
        model = self.cache / verifier.pins.CHECKED / "rv64d.v"
        model.parent.mkdir(parents=True)
        model.write_bytes(MODEL)
        for name in ("trial.json", "packet.md"):
            (self.tmp / name).touch()
        # Replace only the pins of the synthetic model and its generated sources.
        with patch.object(k05_externs, "MODEL", sha(MODEL)):
            self.files = {}
            for control in (None, "permit"):
                files = driver.sources(LINKED[control == "permit"])
                self.files[control] = files | universal.generate(MODEL, files)
        clean = {name: sha(text.encode()) for name, text in self.files[None].items()}
        combined = {control == "permit": sha(self.files[control]["Universal"].encode()) for control in self.files}
        for change in (patch.object(k05_externs, "MODEL", sha(MODEL)),
                       patch.object(verifier.k05_verify, "UNIVERSAL_CHECK", clean["UniversalCheck"]),
                       patch.object(verifier.k06_verify, "UNIVERSAL_REQUIRED", clean["UniversalRequired"]),
                       patch.object(verifier.k07_verify, "UNIVERSAL_RESUMED", clean["UniversalResumed"]),
                       patch.multiple(verifier, UNIVERSAL=combined, UNIVERSAL_DENIED=clean["UniversalDenied"])):
            change.start()
            self.addCleanup(change.stop)

    def semantics(self, control, **changed):
        return verifier.semantics(outputs(self.files[control], control) | changed, self.files[control], MODEL, control)

    def trial(self, phase, case=None, linked=None, edit=lambda log: log):
        _, kind, control = verifier.PHASES[phase]
        files, work = self.files[control], self.tmp / ("kuzelan-trial-" + phase)
        log = f"trial_root {work}\n" + artifact_log(self.cache, files, control)
        for name, output in outputs(files, control).items():
            cwd, argv = driver.command(name, self.cache, self.lean, work)
            code = int(name in driver.CONTROLS.get(control, ()))
            log += f"cwd={cwd} " + " ".join(map(str, argv)) + "\n" + output
            log += (f"{name} exit={code} seconds=0.010000 log_bytes={len(output.encode())} "
                    f"sha256={sha(output.encode())}\n")
        log = edit(log + RESOURCE_LOG)
        (self.tmp / "output.log").write_text(log)
        data = dict(kind=kind, exit_code=int(bool(control)), argv=[], started=1, finished=2, log_sha256=sha(log.encode()))
        # Only the image audit is a stand-in. It has its own tests.
        image = {name: f"{name} {control}" for name in ("window.o", "window.elf", "high.elf", "Checked.lean")}
        image.update({"case": case or ("allow" if control else "deny"),
                      "LoadFiles.v": sha(linked or files["LoadFiles"].encode())})
        with patch.object(k09_image, "audit_log", return_value=image):
            return verifier.audit(self.tmp, data, self.tmp, SAMPLES, self.cache, self.lean, control) | {
                "candidate_sha256": "same"}

    def rejected(self, reason, call, *args, **options):
        with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
            call(*args, **options)

    def test_named_rejection(self):
        for module in driver.CONTROLS["permit"]:
            source = self.files["permit"][module]
            line = source.splitlines().index(PROOF) + 1
            good = REJECTED.format(module, line)
            driver.rejection(module, source, 1, good)
            reason = f"{module}: expected only denied_load_required rejection"
            for bad in ("", REJECTED.format(module, line + 1), good.replace("[1611520634]", "[]"),
                        good.replace("[1611520634]", "[1611520635]"), good + good,
                        good.replace('Unable to unify "[]" with "[1611520634]"', "Timeout!"), good + "Stack overflow\n"):
                self.rejected(reason, driver.rejection, module, source, 1, bad)
            for status in (0, 2, 124, -9):
                self.rejected(reason, driver.rejection, module, source, status, good)

    def test_outputs_and_assumptions(self):
        for control in (None, "permit"):
            permit = control == "permit"
            raw = outputs(self.files[control], control)
            expected = self.semantics(control)
            for stage in ("Window", "Universal"):
                for old, new, reason in (
                    (transcript(permit), transcript(permit, (BASES[1], 128, 10, "x10", 1)), "call 10 x10"),
                    (transcript(permit), transcript(not permit), "call 4 instbits"),
                    *((statements([name]), "", f"{stage}: missing {name}") for name in THEOREMS),
                ):
                    self.assertIn(old, raw[stage])
                    self.rejected(reason, self.semantics, control, **{stage: raw[stage].replace(old, new)})
            # The earlier results are checked again in both cases.
            for stage in ("Round", "Universal"):
                bad = raw[stage].replace(k07_test.transcript(), k07_test.transcript(change=(BASES[0], 0, 7, "mepc", 1)))
                self.rejected("mip 0 call 7 mepc", self.semantics, control, **{stage: bad})
            bad = raw["Resumed"].replace(statements(["resumed_pc_required"]), "")
            self.rejected("Resumed: missing resumed_pc_required", self.semantics, control, Resumed=bad)
            extra = raw["Window"].replace("get_16_random_bits : ", "functional_extensionality_dep : ", 1)
            self.rejected("Window/.*: unknown, duplicate or missing assumptions", self.semantics, control, Window=extra)
            closed = verifier.k05_verify.CLOSED + "\n"
            for bad, reason in (
                (raw["Universal"].removesuffix(closed), "incomplete closed reports"),
                (raw["Universal"].replace("Universal.load_outcome\n", "Window.load_outcome\n"), "missing exports"),
                (raw["Universal"].replace("Arguments load_outcome (valid_reservation ", "Arguments load_outcome ("),
                 "external not quantified: load_outcome"),
            ):
                self.assertNotEqual(bad, raw["Universal"])
                self.rejected(reason, self.semantics, control, Universal=bad)
            self.assertEqual(self.semantics(control), expected)
        # One lemma left out of the single report.
        whole = self.files[None]["Universal"]
        self.files[None]["Universal"] = whole.replace("  existT _ (@slot_history);\n", "")
        self.assertNotEqual(self.files[None]["Universal"], whole)
        self.rejected("lemmas without a report", self.semantics, None)

    def test_one_trial_and_comparison(self):
        trials = {}
        for phase, (_, _, control) in verifier.PHASES.items():
            trials[phase] = good = self.trial(phase)
            case, other = ("allow", "deny") if control else ("deny", "allow")
            self.assertEqual(good["case"], case)
            self.rejected(f"linked permission is {other}", self.trial, phase, case=other)
            self.rejected("compiled input differs from Lean extraction", self.trial, phase, linked=b"other")
            for old, new, reason in (
                ("trial seconds=", "Error: unrelated\ntrial seconds=", "unrelated errors"),
                ("\nAccess exit=0", "\nAccess exit=124", "Access: unexpected exit 124"),
                (" proof/k09/window.s\n", " proof/k09/other.s\n", "wrong pinned or generated"),
                (" build/k07/Steps.v\n", " build/k07/Other.v\n", "wrong pinned or generated"),
            ):
                self.rejected(reason, self.trial, phase, edit=lambda log: log.replace(old, new, 1))
        # An object left by a rejected obligation is not a rejection.
        self.rejected("wrong pinned or generated artifacts", self.trial, "permit",
                      edit=lambda log: log.replace("cwd=", "a" * 64 + " build/k09/Denied.vo\ncwd=", 1))
        verifier.compare_all(trials)
        for phase, name, reason in (("permit", "build/k09/Program.vo", "unexpected mutation"),
                                    ("permit", "build/k09/Window.v", "unexpected mutation"),
                                    ("permit", "build/k07/Round.vo", "unexpected mutation"),
                                    ("restore", "build/k09/Window.vo", "restore changed")):
            changed = trials[phase] | {"identities": trials[phase]["identities"] | {name: "0" * 64}}
            self.rejected(reason, verifier.compare_all, trials | {phase: changed})
        for phase, change, reason in (
            ("restore", {"observations": trials["permit"]["observations"]}, "restore changed observations"),
            ("permit", {"candidate_sha256": "other"}, "changed candidate_sha256"),
            ("permit", {"workdir": trials["proof"]["workdir"]}, "reused trial copy"),
        ):
            self.rejected(reason, verifier.compare_all, trials | {phase: trials[phase] | change})


class Evidence(unittest.TestCase):
    def test_fixed_inputs(self):
        root = verifier.k05_verify.ROOT
        inputs = {name: [verifier.digest(root / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        for name in verifier.PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed pinned input: " + name):
                verifier.check_inputs(inputs | {name: [sha(b"changed"), 420]})
        for name in ("tools/k09.py", "evidence/K0.9.md"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing checkpoint inputs"):
                verifier.check_inputs({key: value for key, value in inputs.items() if key != name})


if __name__ == "__main__":
    unittest.main()
