"""Synthetic K0.7 and K0.8 verifier controls. No compiler, toolchain, QEMU or source mutation in these tests."""

from itertools import product
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k07_verify as verifier
from k07_verify import driver, k05_externs, k07_image, k08_observe, universal
from k03_verify import sha
import test_k05_verify as k05_test
from test_k05_verify import ACTIVE, ALL, MODEL, RESOURCE_LOG, SAMPLES, TYPES
import test_k06_verify as k06_test
from test_k06_verify import statements

BASES = (2147483648, 2279596032)
FULL = ("call_performs opens retires_call traps_call calls_app calls_finish handler_calls saved_pc_returns "
        "entry_calls resumed_call round_calls round_trip same_state agrees_with_k06 linked_trips linked_resume "
        "trip_witness resumed_pc_required calls_firstn certified_call recorded_runs_certified").split()
OTHER = {"fetches": ["plat_term_write"], "user_site": ["plat_term_write"], "does_mret": ["cancel_reservation"],
         "does_read_mepc": ["get_16_random_bits"], "does_write_mepc": ["get_16_random_bits"],
         "active": ACTIVE[1:], "resumed_instruction": ACTIVE[1:]}  # valid_reservation is absent
THEOREMS = ["saved_pc_returns", "round_trip", "resumed_instruction", "agrees_with_k06", "linked_trips", "trip_witness"]
OBLIGATIONS = ["resumed_pc_required", "linked_word_advances"]
REJECTED = 'File "./{}.v", line {}, characters 26-37:\nError: Unable to unify "4104" with "4100".\n'
LINKED = {False: b"Definition first_entry := 1.\n", True: b"Definition first_entry := 2.\n"}
FIELDS = driver.FIELDS
COMPARED = ["observed_program", "observed_call_required", "observed_states_certified", "observed_challenges",
            "recorded_runs_certified"]
CONTROLS = {"proof": None, "repeat": "repeat", "exchange": "exchange", "restore": None}
CALLS = "OneCall 2147487748 291 2147487752; OneCall 2279600132 291\n        2279600136"
SWAPPED = "Mismatch PreTrapPC 2147487748 2147483652;\n        Mismatch PreTrapPC 2279600132 2279596036"
FIRST = ("Some (2%nat, 0%nat, Some 2147487748, Some 2147483652);\n        "
         "Some (2%nat, 0%nat, Some 2279600132, Some 2279596036)")
EXCHANGED = ('File "./Observed.v", line {}, characters 14-25:\nError: Unable to unify\n "['
             + CALLS + ']"\nwith\n "[' + SWAPPED + ']".\n')


def transcript(repeat=False, change=None):
    """Four rows as Rocq prints them. A change is (base, pending, call, field, value)."""
    text = ""
    for pending in (0, 128):
        rows = []
        for base in BASES:
            call, user = base + 4100, base + 4096
            back = call if repeat else call + 4
            on, off, old = 8589934720, 8589934592, 9223372036854775815
            calls = [
                [base, 3, 1, 807403635, 0, 0, user, user, 0, 5, 6, 10, 11, 0, 17, 0, 128, on, old, user, 1,
                 0, 0, 0, 156 if pending else 158],
                [user, 0, 0, 44040851, 0, 0, call, call, 0, 42, 6, 10, 11, 1, 17, 0, 128, on, old, user, 1,
                 0, 0, 0, 57],
                [call, 0, 0, 115, 1, 0, base+4, base+4, 3, 42, 6, 10, 11, 1, 17, 0, 128, off, 8, call, 0, 0, 0, 0, 87],
                [base+4, 3, 1, 873473395, 0, 0, base+8, base+8, 3, 42, 6, call, 11, 2, 17, 0, 128, off, 8, call, 0,
                 0, 0, 0, 136],
                [base+8, 3, 1, 328979 if repeat else 4523283, 0, 0, base+12, base+12, 3, 42, 6, back, 11, 3, 17, 0,
                 128, off, 8, call, 0, 0, 0, 0, 134],
                [base+12, 3, 1, 873795699, 0, 0, base+16, base+16, 3, 42, 6, back, 11, 4, 17, 0, 128, off, 8, back, 0,
                 0, 0, 0, 136],
                [base+16, 3, 1, 305136915, 0, 0, base+20, base+20, 3, 42, 6, 291, 11, 5, 17, 0, 128, off, 8, back, 0,
                 0, 0, 0, 133],
                [base+20, 3, 1, 807403635, 0, 0, back, back, 0, 42, 6, 291, 11, 6, 17, 0, 128, on, 8, back, 0,
                 0, 0, 0, 156],
                [call, 0, 0, 115, 1, 0, base+4, base+4, 3, 42, 6, 291, 11, 6, 17, 0, 128, off, 8, call, 0, 0, 0, 0, 87]
                if repeat else
                [back, 0, 0, 1431, 0, 0, back+4, back+4, 0, 42, 6, 291, back, 7, 17, 0, 128, on, 8, back, 0,
                 0, 0, 0, 58],
            ]
            if change and change[:2] == (base, pending):
                _, _, index, field, value = change
                column = FIELDS.index(field)
                calls[index][column] = calls[index][column] ^ 1 if value is None else value
            rows.append("[" + ";\n         ".join(map(str, [base, pending, *(v for c in calls for v in c)])) + "]")
        text += "     = [" + ";\n        ".join(rows) + "]\n     : list (list Z)\n"
    return text


def verdicts(exchanged=False):
    calls, first = (SWAPPED, FIRST) if exchanged else (CALLS, "None; None")
    return (f"     = [{calls}]\n     : list Verdict\n     = [{first}]\n"
            "     : list (option (nat * nat * option Z * option Z))\n")


class Observations(unittest.TestCase):
    def rejected(self, output, repeat, reason):
        with self.subTest(repeat=repeat, reason=reason), self.assertRaisesRegex(ValueError, reason):
            driver.observations(output, repeat)

    def test_every_field(self):
        for repeat in (False, True):
            good = transcript(repeat)
            expected = driver.observations(good, repeat)
            for base, pending, call, field in product(BASES, (0, 128), range(9), FIELDS):
                self.rejected(transcript(repeat, (base, pending, call, field, None)), repeat,
                              f"^base {base:#x} mip {pending} call {call} {field}: ")
            self.assertEqual(driver.observations(good, repeat), expected)

    def test_specified_failures(self):
        for base, pending in product(BASES, (0, 128)):
            call = base + 4100
            for index, field, value in (
                (7, "pc_after", call), (7, "pc_after", call + 8),  # wrong resumed PC
                (7, "privilege_after", 3), (8, "fetch_privilege", 3),  # return in Machine
                (6, "x10", 292), (7, "x10", call + 4),  # wrong result
                (5, "mepc", call), (7, "mepc", call),  # stale saved PC
                (7, "x5", 5), (4, "x5", 43),  # changed caller register
                (2, "minstret", 2),  # counted ECALL
                (8, "x11", 11), (8, "x11", call + 8), (8, "x11", 0x80001008 if base != BASES[0] else 0x87dff008),
                (8, "pre_dispatch", 1), (8, "instbits", 115),
            ):
                self.rejected(transcript(False, (base, pending, index, field, value)), False,
                              f"^base {base:#x} mip {pending} call {index} {field}: {value} != ")
            # The control must show the same call again, not a return past it.
            for index, field, value in ((7, "pc_after", call + 4), (8, "result_kind", 0), (8, "instbits", 1431),
                                        (8, "mepc", call + 4), (8, "minstret", 7), (8, "pc_after", call + 4)):
                self.rejected(transcript(True, (base, pending, index, field, value)), True,
                              f"^base {base:#x} mip {pending} call {index} {field}: {value} != ")
        for repeat in (False, True):
            self.assertEqual(len(driver.observations(transcript(repeat), repeat)), 4)

    def test_missing_or_extra_data(self):
        for repeat in (False, True):
            good = transcript(repeat)
            first = good[:good.index("     = [[2147483648;\n         128;")]
            last = good.rindex(";\n         ", 0, good.index("];\n"))
            for bad, reason in (
                ("", "missing or unexpected witness"),
                (first, "missing or unexpected witness"),
                (good + first, "missing or unexpected witness"),
                (good + "     = 8\n     : Z\n", "missing or unexpected witness"),
                (good[:last] + good[good.index("];\n"):], "witness length"),  # a missing field
                (re.sub(r"(;\n         \d+){25}\];", "];", good, count=1), "witness length"),  # a missing call
                (good.replace("[2147483648;\n         128;", "[2147483648;\n         0;"), "base or incoming mip"),
                (good.replace("[2279596032;\n         0;", "[2147483648;\n         0;"), "base or incoming mip"),
                (transcript(not repeat), "^base 0x80000000 mip 0 call 4 instbits: "),
            ):
                self.assertNotEqual(bad, good)
                self.rejected(bad, repeat, reason)
            self.assertEqual(len(driver.observations(good, repeat)), 4)


class Sources(unittest.TestCase):
    def test_one_line_control(self):
        clean, changed = driver.assembly(False), driver.assembly(True)
        self.assertEqual(clean, (verifier.ROOT / "proof/k07/trip.s").read_text())
        pairs = zip(clean.splitlines(), changed.splitlines(), strict=True)
        self.assertEqual([p for p in pairs if p[0] != p[1]], [("    addi x10, x10, 4", "    addi x10, x10, 0")])
        # No Rocq source depends on the case except through the linked bytes, or on a run except through Traces.
        self.assertEqual({k for k, v in driver.sources(LINKED[False], "a").items()
                          if v != driver.sources(LINKED[True], "a")[k]}, {"Files"})
        self.assertEqual({k for k, v in driver.sources(LINKED[False], "a").items()
                          if v != driver.sources(LINKED[False], "b")[k]}, {"Traces"})

    @patch.object(k05_externs, "MODEL", sha(MODEL))
    def test_universal_arguments(self):
        files = driver.sources(LINKED[False])
        generated = universal.generate(MODEL, files)
        body, after = generated["Universal"].split("End K05Externals.\n")
        self.assertEqual(re.findall(r"^Variable (\w+) : (\w+)\.", body, re.M), list(TYPES.items()))
        self.assertFalse(re.search(r"^Axiom |^Print Assumptions |K0[5-8] Require", body, re.M))
        for module, start in (("Steps", "Definition Allowed"), ("Round", "Inductive HandlerCase"),
                              ("Decode", "Definition field_count"), ("Certified", "Definition observe")):
            self.assertIn(files[module][files[module].index(start):].partition("Print Assumptions")[0], body)
        reports = re.findall(r"^Print Assumptions (\w+)\.", after, re.M)
        direct = [n for m in verifier.MODULES if m not in ("Check", "Required", "Resumed", "Observed")
                  for n in k05_externs.reports(files[m])]
        self.assertEqual(reports, [*direct, *("witness_" + name for name in ALL)])
        # The K0.5 and K0.6 obligations are generated as before.
        prior = universal.k06.generate(MODEL, {name: files[name] for name in universal.PRIOR})
        for name in ("UniversalCheck", "UniversalRequired"):
            self.assertEqual(generated[name], prior[name])

        control = generated["UniversalResumed"]
        entry = [name for name in ALL if name in ACTIVE or name == "plat_term_read"]
        self.assertEqual(re.findall(r"^Variable (\w+) : (\w+)\.", control, re.M),
                         [(name, TYPES[name]) for name in entry])
        self.assertIn("@Universal.calls\n  " + " ".join(ACTIVE) + ".", control)
        self.assertIn("@Universal.linked_resume\n  " + " ".join(entry) + ".", control)
        self.assertNotIn("witness_", control)
        resumed = files["Resumed"]
        self.assertIn(resumed[resumed.index("Theorem "):resumed.index("Print Assumptions")], control)
        repeated = files | {"Round": files["Round"] + "Print Assumptions window.\n"}
        early = files | {"Steps": "From K07 Require Import Round.\n" + files["Steps"]}
        for bad, reason in ((dict(reversed(files.items())), "import order"), (repeated, "duplicate assumption"),
                            (early, "Steps: missing imports")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                universal.generate(MODEL, bad)


def needs(name):
    return ACTIVE if name in FULL else OTHER.get(name, [])


def report(name):
    axioms = "".join(f"{key} : {TYPES[key]}\n" for key in needs(name))
    return "Axioms:\n" + axioms if axioms else verifier.k05_verify.CLOSED + "\n"


def exported(module, names):
    text = ""
    for name in names:
        extra = ["plat_term_read"] if name == "linked_resume" else []
        taken = ACTIVE if name == "calls" else [key for key in ALL if key in (*needs(name), *extra)]
        if taken:
            text += f"Arguments {name} ({' '.join(taken)})%_function_scope\n  mem s\n"
        text += f"Expands to: Constant Riscv.{module}.{name}\n"
    return text


def outputs(files, control=None):
    closed = verifier.k05_verify.CLOSED + "\n"
    repeat = control == "repeat"
    result = k06_test.outputs(files, False) if control != "exchange" else k06_test.outputs(
        files | {name: "" for name in driver.UNIVERSAL}, False)
    result.update(image="rocq " + files["Files"].encode().hex() + "\n", observe="run\n")
    names = {module: k05_externs.reports(files[module]) for module in (*universal.MODULES, "Observed") if module in files}
    for module in names:
        result[module] = "".join(map(report, names[module]))
    rows = transcript(repeat) + statements(THEOREMS)
    result["Round"] = rows + result["Round"]
    result["Certified"] += statements(["certified_call"])
    result["Traces"] = ""
    if control != "exchange":
        proofs = [name for module in universal.MODULES for name in names[module]]
        start = result["Universal"].index("Arguments ")
        start = min(start, result["Universal"].index("Expands to: "))
        prior, rest = result["Universal"][:start], result["Universal"][start:]
        end = rest.index(closed)
        result["Universal"] = (prior + rows + statements(["certified_call"]) + rest[:end]
                               + exported("Universal", ["start", "Holds", "linked", "word_at", "calls", *proofs])
                               + rest[end:] + closed * len(proofs))
        result["UniversalResumed"] = (exported("UniversalResumed", OBLIGATIONS) + closed * 2 + statements(OBLIGATIONS))
    result["Resumed"] = "".join(map(report, OBLIGATIONS)) + statements(OBLIGATIONS)
    if repeat:
        for module in ("Resumed", "UniversalResumed"):
            line = files[module].splitlines().index("  all: clear; vm_compute; reflexivity.") + 1
            result[module] = REJECTED.format(module, line)
    elif control == "exchange":
        lines = [n for n, text in enumerate(files["Observed"].splitlines(), 1) if text == "  vm_compute. reflexivity."]
        result["Observed"] = verdicts(True) + EXCHANGED.format(lines[1])
    else:
        result["Observed"] = verdicts() + result["Observed"] + statements(COMPARED)
    return {stage: result[stage] for stage in driver.stages(control)}


def artifact_log(cache, files, control):
    ids = {"proof/k07/trip.s": sha(driver.assembly(control == "repeat").encode())}
    for name, source in files.items():
        path = str(driver.folder(name) / name) + ".v"
        ids[path] = sha(source.encode())
        if name not in driver.CONTROLS.get(control, ()):
            # These have the same source in both cases. Their objects also depend on Files.
            linked = files["Files"] if name in ("Round", "Certified", "UniversalCheck", "UniversalRequired") else ""
            ids[path + "o"] = (verifier.k03.CONFIG_VO if name == "Config" else
                               sha(("object" + source + linked).encode()))
    return k05_test.artifact_log(cache, {}, False) + "".join(f"{pin} {name}\n" for name, pin in ids.items())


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
        run = dict(trace=[[k, *range(65)] for k in range(10)], before=[0], after=[0])
        self.runs = {"linked": run, "high": run | {"before": [1]}}
        swapped = {name: k08_observe.exchange(run) for name, run in self.runs.items()}
        with patch.object(k05_externs, "MODEL", sha(MODEL)):
            self.files = {}
            for control in (None, "repeat"):
                files = driver.sources(LINKED[control == "repeat"])
                traces = {} if control else driver.sources(LINKED[False], k08_observe.traces_source(self.runs))
                self.files[control] = files | traces | universal.generate(MODEL, files)
            self.files["exchange"] = driver.sources(LINKED[False], k08_observe.traces_source(swapped))
        clean = {name: sha(text.encode()) for name, text in self.files[None].items()}
        combined = {control == "repeat": sha(self.files[control]["Universal"].encode()) for control in (None, "repeat")}
        for change in (patch.object(k05_externs, "MODEL", sha(MODEL)),
                       patch.object(verifier.k05_verify, "UNIVERSAL_CHECK", clean["UniversalCheck"]),
                       patch.object(verifier.k06_verify, "UNIVERSAL_REQUIRED", clean["UniversalRequired"]),
                       patch.multiple(verifier, UNIVERSAL=combined, UNIVERSAL_RESUMED=clean["UniversalResumed"])):
            change.start()
            self.addCleanup(change.stop)

    def semantics(self, control, **changed):
        raw = outputs(self.files[control], control) | changed
        return verifier.semantics(raw, self.files[control], MODEL, control)

    def trial(self, phase, case=None, linked=None, runs=None, edit=lambda log: log):
        _, kind, control = verifier.PHASES[phase]
        files, work = self.files[control], self.tmp / ("kuzelan-trial-" + phase)
        log = f"trial_root {work}\n" + artifact_log(self.cache, files, control)
        for name, output in outputs(files, control).items():
            cwd, argv = driver.command(name, self.cache, self.lean, "qemu", work)
            code = int(name in driver.CONTROLS.get(control, ()))
            log += f"cwd={cwd} " + " ".join(map(str, argv)) + "\n" + output
            log += (f"{name} exit={code} seconds=0.010000 log_bytes={len(output.encode())} "
                    f"sha256={sha(output.encode())}\n")
        log = edit(log + RESOURCE_LOG)
        (self.tmp / "output.log").write_text(log)
        data = dict(kind=kind, exit_code=int(bool(control)), argv=[], started=1, finished=2, log_sha256=sha(log.encode()))
        # Only the image and QEMU audits are stand-ins. They have their own tests.
        repeat = control == "repeat"
        image = {name: f"{name} {repeat}" for name in ("trip.o", "trip.elf", "high.elf", "Checked.lean")}
        image.update({"case": case or ("repeat" if repeat else "advance"),
                      "Files.v": sha(linked or files["Files"].encode())})
        with patch.object(k07_image, "audit_log", return_value=image), \
                patch.object(k08_observe, "audit_log", return_value=runs or self.runs):
            return verifier.audit(self.tmp, data, self.tmp, SAMPLES, self.cache, self.lean, "qemu", control) | {
                "candidate_sha256": "same"}

    def rejected(self, reason, call, *args, **options):
        with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
            call(*args, **options)

    def test_named_rejection(self):
        for module in driver.CONTROLS["repeat"]:
            source = self.files["repeat"][module]
            lines = [n for n, text in enumerate(source.splitlines(), 1)
                     if text == "  all: clear; vm_compute; reflexivity."]
            self.assertEqual(len(lines), 2)
            good = REJECTED.format(module, lines[0])
            driver.rejection(module, source, 1, good)
            reason = f"{module}: expected only resumed_pc_required rejection"
            for bad in ("", REJECTED.format(module, lines[1]),  # linked_word_advances
                        REJECTED.format(module, lines[0] - 1), good.replace("26-37", "2-12"),
                        good.replace('"4104" with "4100"', '"4100" with "4104"'), good.replace('"4100"', '"4108"'),
                        good.replace('Unable to unify "4104" with "4100"', "Syntax error: illegal begin of vernac"),
                        good.replace(f"{module}.v", "Round.v"), good + good, "Warning\n" + good,
                        good + "Error: Timeout!\n", good + "Stack overflow\n"):
                self.rejected(reason, driver.rejection, module, source, 1, bad)
            for status in (0, 2, 124, 137, -9):
                self.rejected(reason, driver.rejection, module, source, status, good)

    def test_named_mismatch(self):
        source = self.files["exchange"]["Observed"]
        lines = [n for n, text in enumerate(source.splitlines(), 1) if text == "  vm_compute. reflexivity."]
        good = verdicts(True) + EXCHANGED.format(lines[1])
        driver.mismatch(source, 1, good)
        for bad, reason in (
            (verdicts() + EXCHANGED.format(lines[1]), "unexpected verdicts"),
            (good.replace("PreTrapPC", "TrapEntryPC"), "unexpected verdicts"),
            (good.replace("2147487748 2147483652;", "2147483652 2147487748;", 1), "unexpected verdicts"),
            (good.replace("(2%nat", "(3%nat", 1), "unexpected verdicts"),
            (verdicts(True), "expected only observed_call_required"),
            (verdicts(True) + EXCHANGED.format(lines[0]), "expected only observed_call_required"),  # observed_program
            (verdicts(True) + EXCHANGED.format(lines[2]), "expected only observed_call_required"),
            (good + "Error: Timeout!\n", "expected only observed_call_required"),
            (verdicts(True) + f'File "./Observed.v", line {lines[1]}, characters 14-25:\nError: Stack overflow.\n',
             "expected only observed_call_required"),
        ):
            self.rejected(reason, driver.mismatch, source, 1, bad)
        for status in (0, 2, 124, -9):
            self.rejected("expected only observed_call_required", driver.mismatch, source, status, good)

    def test_comparison_outputs(self):
        raw = outputs(self.files[None])
        self.assertEqual(self.semantics(None)["verdicts"]["differences"], ["None", "None"])
        for old, new, reason in (
            (verdicts(), verdicts(True), "unexpected verdicts"),
            (verdicts(), "", "unexpected verdicts"),
            ("[None; None]", "[None; Some (1%nat, 0%nat, Some 1, Some 2)]", "unexpected verdicts"),
            ("OneCall 2279600132 291", "OneCall 2279600132 292", "unexpected verdicts"),
            *((statements([name]), "", f"Observed: missing {name}") for name in COMPARED),
        ):
            self.assertIn(old, raw["Observed"])
            self.rejected(reason, self.semantics, None, Observed=raw["Observed"].replace(old, new))
        self.rejected("Certified: missing certified_call", self.semantics, None,
                      Certified=raw["Certified"].replace(statements(["certified_call"]), ""))
        self.rejected("Observed: unexpected verdicts", self.semantics, "exchange", Observed=raw["Observed"])

    def test_outputs_and_assumptions(self):
        for control in (None, "repeat"):
            repeat = control == "repeat"
            files, raw = self.files[control], outputs(self.files[control], control)
            expected = self.semantics(control)
            for stage in ("Round", "Universal"):
                wrong = transcript(repeat, (BASES[1], 128, 7, "mepc", 1))
                for old, new, reason in (
                    (transcript(repeat), wrong, "call 7 mepc"),
                    (transcript(repeat), transcript(not repeat), "call 4 instbits"),
                    (transcript(repeat), "", "missing or unexpected witness"),
                    *((statements([name]), "", f"{stage}: missing {name}") for name in THEOREMS),
                ):
                    self.assertIn(old, raw[stage])
                    self.rejected(reason, self.semantics, control, **{stage: raw[stage].replace(old, new)})
            # The earlier results are checked again in both cases.
            for stage in ("Trap", "Universal"):
                bad = raw[stage].replace(k06_test.transcript(), k06_test.transcript(change=(0, 2, "mcause", 2)))
                self.rejected("mip 0 call 2 mcause", self.semantics, control, **{stage: bad})
            for stage in ("Required", "UniversalRequired"):
                bad = raw[stage].replace(statements(["ecall_cause_required"]), "")
                self.rejected(f"{stage}: missing ecall_cause_required", self.semantics, control, **{stage: bad})
            good = raw["Round"]
            for name, text in (("round_trip", report("round_trip") + "functional_extensionality_dep : Prop\n"),
                               ("round_trip", report("count_next")), ("count_next", report("fetches")),
                               ("resumed_instruction", report("round_trip"))):
                names = k05_externs.reports(files["Round"])
                head = good[:re.search(r"^(Axioms:|Closed )", good, re.M).start()]
                bad = head + "".join(text if key == name else report(key) for key in names)
                self.rejected(f"Round/{name}: unknown, duplicate or missing assumptions", self.semantics, control,
                              Round=bad)
            good = raw["Universal"]
            closed = verifier.k05_verify.CLOSED + "\n"
            for bad, reason in (
                (good.removesuffix(closed), "incomplete closed reports"),
                (good.removesuffix(closed) + "Axioms:\next0 : bool\n", "incomplete closed reports"),
                (good.replace("Universal.round_trip\n", "Round.round_trip\n"), "Universal: missing exports"),
                (good.replace("Arguments calls (valid_reservation ", "Arguments calls ("), "wrong binding: calls"),
                (good.replace("Arguments round_trip (valid_reservation ", "Arguments round_trip ("),
                 "external not quantified: round_trip"),
            ):
                self.assertNotEqual(bad, good)
                self.rejected(reason, self.semantics, control, Universal=bad)
            self.assertEqual(self.semantics(control), expected)

    def test_one_trial_and_comparison(self):
        trials = {}
        for phase, control in CONTROLS.items():
            trials[phase] = good = self.trial(phase)
            case, other = ("repeat", "advance") if control == "repeat" else ("advance", "repeat")
            self.assertEqual(good["case"], case)
            self.rejected(f"linked instruction is {other}", self.trial, phase, case=other)
            self.rejected("compiled input differs from Lean extraction", self.trial, phase, linked=b"other")
            for old, new, reason in (
                ("trial seconds=", "Error: unrelated\ntrial seconds=", "unrelated errors"),
                ("\nSteps exit=0", "\nSteps exit=124", "Steps: unexpected exit 124"),
                (" proof/k07/trip.s\n", " proof/k07/other.s\n", "wrong pinned or generated"),
                (" build/k06/Trap.v\n", " build/k06/Other.v\n", "wrong pinned or generated"),
            ):
                self.rejected(reason, self.trial, phase, edit=lambda log: log.replace(old, new, 1))
            if control != "repeat":  # the compiled traces are the recorded ones
                self.rejected("wrong pinned or generated", self.trial, phase,
                              runs=self.runs | {"high": self.runs["linked"]})
        # An object left by a rejected obligation is not a rejection.
        for phase, name in (("repeat", "build/k07/Resumed.vo"), ("exchange", "build/k08/Observed.vo")):
            self.rejected("wrong pinned or generated artifacts", self.trial, phase,
                          edit=lambda log: log.replace("cwd=", "a" * 64 + f" {name}\ncwd=", 1))

        verifier.compare_all(trials)
        for phase, name, reason in (("repeat", "build/k07/Steps.vo", "unexpected mutation"),
                                    ("repeat", "build/k07/Round.v", "unexpected mutation"),
                                    ("repeat", "build/k08/Decode.vo", "unexpected mutation"),
                                    ("exchange", "build/k08/Observed.v", "unexpected exchange"),
                                    ("exchange", "build/k08/Certified.vo", "unexpected exchange"),
                                    ("exchange", "build/k07/Files.v", "unexpected exchange"),
                                    ("restore", "build/k07/Round.vo", "restore changed"),
                                    ("restore", "build/k08/Traces.v", "restore changed")):
            changed = trials[phase] | {"identities": trials[phase]["identities"] | {name: "0" * 64}}
            self.rejected(reason, verifier.compare_all, trials | {phase: changed})
        for phase, change, reason in (
            ("restore", {"observations": trials["repeat"]["observations"]}, "restore changed observations"),
            ("restore", {"verdicts": trials["exchange"]["verdicts"]}, "restore changed verdicts"),
            ("exchange", {"workdir": trials["proof"]["workdir"]}, "reused trial copy"),
            ("exchange", {"artifacts": trials["repeat"]["artifacts"]}, "exchange changed artifacts"),
            ("exchange", {"direct_reports": {}}, "exchange changed direct_reports"),
            ("exchange", {"recorded": "0" * 64}, "exchange changed the recording"),
        ):
            self.rejected(reason, verifier.compare_all, trials | {phase: trials[phase] | change})
        verifier.compare_all(trials)


class Evidence(unittest.TestCase):
    def test_fixed_inputs(self):
        inputs = {name: [verifier.digest(verifier.ROOT / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        for name in verifier.PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed pinned input: " + name):
                verifier.check_inputs(inputs | {name: [sha(b"changed"), 420]})
        for name in ("tools/k07.py", "tools/k08_observe.py", "evidence/K0.8.md"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing checkpoint inputs"):
                verifier.check_inputs({key: value for key, value in inputs.items() if key != name})


if __name__ == "__main__":
    unittest.main()
