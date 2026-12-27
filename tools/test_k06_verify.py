"""Synthetic K0.6 verifier controls. No compiler, toolchain or source mutation in these tests."""

from itertools import product
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k06_verify as verifier
from k06_verify import driver, k05_externs, k06_image, sha, universal
import test_k05_verify as k05_test
from test_k05_verify import ACTIVE, ALL, MODEL, RESOURCE_LOG, SAMPLES, TYPES

FIELDS = ("pc_before fetch_privilege fetch_trigger_reentrance instbits result_kind pre_dispatch pc_after "
          "nextpc_after privilege_after x5 x6 minstret mcycle mtime mip mstatus mcause mepc mtval mscratch "
          "post_dispatch retbool event_count").split()
# mstatus, mcause, mepc and mtval before the trap.
BEFORE = [8589934720, 9223372036854775815, 2147487744, 1]
FULL = ("before_active cut_performs cut_trap call_trap cut_csrrw call_csrrw and_then_performs pair_performs "
        "through_entry through_handler linked_image linked_entry trap_witness ecall_cause_required").split()
THEOREMS = ["saved_values", "through_entry", "through_handler", "linked_image", "trap_witness"]
OBLIGATIONS = ["ecall_cause_required", "linked_word_is_ecall"]
REJECTED = 'File "./{}.v", line {}, characters 14-25:\nError: Unable to unify "8" with "2".\n'
BYTES = {False: b"Definition byte0 := 115.\n", True: b"Definition byte0 := 16.\n"}


def transcript(illegal=False, change=None):
    """Both rows as Rocq prints them. A change is (pending, call, field, value)."""
    word, kind = (3221229683, 2) if illegal else (115, 1)
    after = [8589934592, 2 if illegal else 8, 2147487748, 3221229683 if illegal else 0]
    rows = []
    for pending in (0, 128):
        calls = [
            [2147483648, 3, 1, 807403635, 0, 0, 2147487744, 2147487744, 0, 5, 6, 0, 17, 0, 128, *BEFORE,
             0, 0, 0, 156 if pending else 158],
            [2147487744, 0, 0, 44040851, 0, 0, 2147487748, 2147487748, 0, 42, 6, 1, 17, 0, 128, *BEFORE,
             0, 0, 0, 57],
            [2147487748, 0, 0, word, kind, 0, 2147483652, 2147483652, 3, 42, 6, 1, 17, 0, 128, *after,
             0, 0, 0, 87],
            [2147483652, 3, 1, 872583283, 0, 0, 2147483656, 2147483656, 3, 42, 6, 2, 17, 0, 128, *after,
             42, 0, 0, 137],
        ]
        if change and change[0] == pending:
            _, call, field, value = change
            index = FIELDS.index(field)
            calls[call][index] = calls[call][index] ^ 1 if value is None else value
        values = [pending, *(value for call in calls for value in call)]
        rows.append("     = [" + ";\n        ".join(map(str, values)) + "]\n     : list Z\n")
    return "".join(rows)


class Observations(unittest.TestCase):
    def rejected(self, output, illegal, reason):
        with self.subTest(illegal=illegal, reason=reason), self.assertRaisesRegex(ValueError, reason):
            driver.observations(output, illegal)

    def test_every_field(self):
        for illegal in (False, True):
            good = transcript(illegal)
            expected = driver.observations(good, illegal)
            for pending, call, field in product((0, 128), range(4), FIELDS):
                self.rejected(transcript(illegal, (pending, call, field, None)), illegal,
                              f"^mip {pending} call {call} {field}: ")
            self.assertEqual(driver.observations(good, illegal), expected)

    def test_specified_failures(self):
        common = [
            (2, "mepc", 0x80001008),  # the following address
            (2, "mstatus", 0x200001800),  # previous privilege Machine
            (2, "pc_after", 0x80001000),  # vector U
            (2, "nextpc_after", 0x80001000),
            (2, "privilege_after", 0),
            (2, "minstret", 2),  # counted as retired
            (2, "result_kind", 0),
            (2, "instbits", 0x00100073),
            (2, "pre_dispatch", 1),  # delivery in place of masking
            (2, "post_dispatch", 1),
            (3, "pre_dispatch", 1),
            (3, "mscratch", 0),
        ]
        cases = {
            False: [(2, "mcause", 2**63 + 8), (2, "mcause", 2), (2, "mcause", 11), (2, "mtval", 1),
                    (2, "instbits", 0xc0001073), (2, "result_kind", 2)],
            True: [(2, "mcause", 2**63 + 2), (2, "mcause", 8), (2, "mtval", 0),
                   (2, "instbits", 0x73), (2, "result_kind", 1)],
        }
        for illegal, pending in product((False, True), (0, 128)):
            for call, field, value in common + cases[illegal]:
                self.rejected(transcript(illegal, (pending, call, field, value)), illegal,
                              f"^mip {pending} call {call} {field}: {value} != ")
            self.assertEqual(len(driver.observations(transcript(illegal), illegal)), 2)

    def test_missing_or_extra_data(self):
        for illegal in (False, True):
            good = transcript(illegal)
            row = good[:good.index("     = [128")]
            for bad, reason in (
                ("", "missing or unexpected witness"),
                (row, "missing or unexpected witness"),
                (good + row, "missing or unexpected witness"),
                (good + "     = 8\n     : Z\n", "missing or unexpected witness"),
                (good.replace(";\n        17", "", 1), "witness length"),
                (good.replace(";\n        17", ";\n        17;\n        17", 1), "witness length"),
                (good.replace("     = [128", "     = [0"), "incoming mip"),
                (transcript(not illegal), "^mip 0 call 2 instbits: "),
            ):
                self.rejected(bad, illegal, reason)
            self.assertEqual(len(driver.observations(good, illegal)), 2)


class Sources(unittest.TestCase):
    def test_one_line_control(self):
        clean, changed = driver.assembly(False), driver.assembly(True)
        self.assertEqual(clean, (verifier.ROOT / "proof/k06/trap.s").read_text())
        pairs = zip(clean.splitlines(), changed.splitlines(), strict=True)
        self.assertEqual([p for p in pairs if p[0] != p[1]], [("    ecall", "    csrrw x0, 0xc00, x0")])
        # No Rocq source depends on the case except through the linked bytes.
        self.assertEqual({k for k, v in driver.sources(BYTES[False]).items()
                          if v != driver.sources(BYTES[True])[k]}, {"Bytes"})

    @patch.object(k05_externs, "MODEL", sha(MODEL))
    def test_universal_arguments(self):
        files = driver.sources(BYTES[False])
        generated = universal.generate(MODEL, files)
        body, after = generated["Universal"].split("End K05Externals.\n")
        self.assertEqual(re.findall(r"^Variable (\w+) : (\w+)\.", body, re.M), list(TYPES.items()))
        self.assertFalse(re.search(r"^Axiom |^Print Assumptions |K0[56] Require", body, re.M))
        self.assertIn(files["Trap"][files["Trap"].index("Inductive Case"):files["Trap"].index("Print Assum")], body)
        witnesses = r"^Definition witness_(\w+) : (\w+)\."
        self.assertFalse(re.findall(witnesses, body, re.M))
        self.assertEqual(re.findall(witnesses, after, re.M), list(TYPES.items()))
        reports = re.findall(r"^Print Assumptions (\w+)\.", after, re.M)
        direct = [n for m in verifier.MODULES[:-1] if m != "Check" for n in k05_externs.reports(files[m])]
        self.assertEqual(reports, [*direct, *("witness_" + name for name in ALL)])
        self.assertEqual(re.findall(r"^About (\w+)\.", after, re.M), [*universal.EXPORTS, *direct])

        control = generated["UniversalRequired"]
        entry = [name for name in ALL if name in ACTIVE or name == "plat_term_read"]
        self.assertEqual(re.findall(r"^Variable (\w+) : (\w+)\.", control, re.M),
                         [(name, TYPES[name]) for name in entry])
        self.assertIn("@Universal.three_calls\n  " + " ".join(ACTIVE) + ".", control)
        self.assertIn("@Universal.linked_entry\n  " + " ".join(entry) + ".", control)
        self.assertNotIn("witness_", control)
        required = files["Required"]
        self.assertIn(required[required.index("Theorem "):required.index("Print Assumptions")], control)

        reordered = dict(reversed(files.items()))
        repeated = files | {"Trap": files["Trap"] + "Print Assumptions exec_bind.\n"}
        library = files | {"Trap": "From Stdlib Require Import Reals.\n" + files["Trap"]}
        early = files | {"Bytes": "From K06 Require Import Trap.\n"}
        for bad, reason in ((reordered, "import order"), (repeated, "duplicate assumption"),
                            (library, "Trap: new library"), (early, "Bytes: missing imports")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                universal.generate(MODEL, bad)
        self.assertEqual(universal.generate(MODEL, files), generated)


def needs(name):
    if name in FULL:
        return ACTIVE
    if name in ("active_trap", "active_csrrw"):
        return ACTIVE[1:]  # valid_reservation is absent
    if name in ("site_call", "site_vector"):
        return ["plat_term_write"]
    return re.findall(r"^(\w+) :", k05_test.assumption_report(name), re.M)


def report(name):
    axioms = "".join(f"{key} : {TYPES[key]}\n" for key in needs(name))
    return "Axioms:\n" + axioms if axioms else verifier.CLOSED + "\n"


def exported(module, names):
    text = ""
    for name in names:
        # As in Rocq, some proofs also take externals they do not depend on.
        extra = {"linked_entry": ["plat_term_read"], "saved_values": ["ext1"]}.get(name, [])
        taken = ACTIVE if name == "three_calls" else [key for key in ALL if key in (*needs(name), *extra)]
        if taken:
            text += f"Arguments {name} ({' '.join(taken)})%_function_scope\n  mem s\n"
        text += f"Expands to: Constant Riscv.{module}.{name}\n"
    return text


def statements(names):
    return "".join(f"{name}\n     : Prop\n" for name in names)


def outputs(files, illegal):
    result = {"image": "rocq " + files["Bytes"].encode().hex() + "\n"}
    names = {module: k05_externs.reports(files[module]) for module in verifier.MODULES}
    for module in verifier.MODULES:
        result[module] = "".join(map(report, names[module]))
    prior = k05_test.transcript() + statements(["two_steps", "witness_retired"])
    rows = transcript(illegal) + statements(THEOREMS)
    result["Entry"] = prior + result["Entry"]
    result["Trap"] = rows + result["Trap"]
    result["Check"] += statements(["user_mode_required"])
    result["UniversalCheck"] = (exported("UniversalCheck", ["user_mode_required"]) + verifier.CLOSED + "\n"
                                + statements(["user_mode_required"]))
    proofs = [name for module in verifier.MODULES[:-1] if module != "Check" for name in names[module]]
    exports = ["exec", "profile_regs", "Placed", "linked_word", "three_calls", *proofs]
    closed = (verifier.CLOSED + "\n") * (len(proofs) + 83)
    result["Universal"] = prior + rows + exported("Universal", exports) + closed
    if illegal:
        for module in driver.CONTROLS:
            line = files[module].splitlines().index("  vm_compute. reflexivity.") + 1
            result[module] = REJECTED.format(module, line)
    else:
        result["Required"] += statements(OBLIGATIONS)
        result["UniversalRequired"] = (exported("UniversalRequired", OBLIGATIONS)
                                       + (verifier.CLOSED + "\n") * 2 + statements(OBLIGATIONS))
    return {stage: result[stage] for stage in driver.STAGES}


def artifact_log(cache, files, illegal):
    ids = {"proof/k06/trap.s": sha(driver.assembly(illegal).encode())}
    for name, source in files.items():
        path = str(driver.folder(name) / name) + ".v"
        ids[path] = sha(source.encode())
        if not (illegal and name in driver.CONTROLS):
            # These have the same source in both cases. Their objects also depend on Bytes.
            linked = files["Bytes"] if name in ("Trap", "UniversalCheck") else ""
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
        with patch.object(k05_externs, "MODEL", sha(MODEL)):
            self.files = {}
            for illegal in (False, True):
                files = driver.sources(BYTES[illegal])
                self.files[illegal] = files | universal.generate(MODEL, files)
        combined = {illegal: sha(files["Universal"].encode()) for illegal, files in self.files.items()}
        required = sha(self.files[False]["UniversalRequired"].encode())
        prior = sha(self.files[False]["UniversalCheck"].encode())
        for change in (patch.object(k05_externs, "MODEL", sha(MODEL)),
                       patch.object(verifier.k05_verify, "UNIVERSAL_CHECK", prior),
                       patch.multiple(verifier, UNIVERSAL=combined, UNIVERSAL_REQUIRED=required)):
            change.start()
            self.addCleanup(change.stop)

    def semantics(self, illegal, **changed):
        raw = outputs(self.files[illegal], illegal) | changed
        return verifier.semantics(raw, self.files[illegal], MODEL, illegal)

    def trial(self, kind, case=None, linked=None, status=None, edit=lambda log: log, samples=SAMPLES, **changed):
        illegal = kind == "mutation"
        files, work = self.files[illegal], self.tmp / ("kuzelan-trial-" + kind)
        log = f"trial_root {work}\n" + artifact_log(self.cache, files, illegal)
        for name, output in (outputs(files, illegal) | changed).items():
            cwd, argv = driver.command(name, self.cache, self.lean, work)
            code = int(illegal and name in driver.CONTROLS)
            log += f"cwd={cwd} " + " ".join(map(str, argv)) + "\n" + output
            log += (f"{name} exit={code} seconds=0.010000 log_bytes={len(output.encode())} "
                    f"sha256={sha(output.encode())}\n")
        log = edit(log + RESOURCE_LOG)
        (self.tmp / "output.log").write_text(log)
        data = dict(kind=kind, exit_code=int(illegal), argv=[], started=1, finished=2, log_sha256=sha(log.encode()))
        # Only the image audit is a stand-in. It has its own tests.
        image = {name: f"{name} {illegal}" for name in ("trap.o", "trap.elf", "Checked.lean")}
        image.update({"case": case or ("illegal" if illegal else "ecall"),
                      "Bytes.v": sha(linked or files["Bytes"].encode())})
        with patch.object(k06_image, "audit_log", return_value=image):
            return verifier.audit(self.tmp, data, self.tmp, self.cache, self.lean, samples) | {
                "candidate_sha256": "same"}

    def rejected(self, reason, call, *args, **options):
        with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
            call(*args, **options)

    def test_named_rejection(self):
        for module, line in (("Required", 16), ("UniversalRequired", None)):
            source = self.files[True][module]
            lines = [n for n, text in enumerate(source.splitlines(), 1) if text == "  vm_compute. reflexivity."]
            self.assertEqual(len(lines), 2)
            self.assertIn(line, (lines[0], None))
            good = REJECTED.format(module, lines[0])
            driver.rejection(module, source, 1, good)
            reason = f"{module}: expected only ecall_cause_required rejection"
            for bad in ("", REJECTED.format(module, lines[1]),  # linked_word_is_ecall
                        REJECTED.format(module, lines[0] - 1), good.replace("14-25", "2-12"),
                        good.replace('"8" with "2"', '"2" with "8"'), good.replace('"2"', '"11"'),
                        good.replace('Unable to unify "8" with "2"', "Syntax error: illegal begin of vernac"),
                        good.replace(f"{module}.v", "Trap.v"), good + good, "Warning\n" + good,
                        good + "Error: Timeout!\n", good + "Stack overflow\n"):
                self.rejected(reason, driver.rejection, module, source, 1, bad)
            for status in (0, 2, 124, 137, -9):
                self.rejected(reason, driver.rejection, module, source, status, good)
            driver.rejection(module, source, 1, good)

    def test_both_outputs_are_compared(self):
        for illegal in (False, True):
            raw = outputs(self.files[illegal], illegal)
            expected = self.semantics(illegal)
            for stage in ("Trap", "Universal"):
                for old, new, reason in (
                    (transcript(illegal), transcript(illegal, (128, 2, "mepc", 0x80001008)), "call 2 mepc"),
                    (transcript(illegal), transcript(not illegal), "call 2 instbits"),
                    (transcript(illegal), "", "missing or unexpected witness"),
                    *((statements([name]), "", f"{stage}: missing {name}") for name in THEOREMS),
                ):
                    self.assertIn(old, raw[stage])
                    self.rejected(reason, self.semantics, illegal, **{stage: raw[stage].replace(old, new)})
            for stage in ("Entry", "Universal"):
                bad = raw[stage].replace(k05_test.transcript(), k05_test.transcript(change=(0, 1, "x5")))
                self.rejected("mip 0 call 1 x5", self.semantics, illegal, **{stage: bad})
            for stage in ("Check", "UniversalCheck"):  # K0.5's own check, in both cases
                self.rejected(f"{stage}: missing user_mode_required", self.semantics, illegal,
                              **{stage: raw[stage].replace(statements(["user_mode_required"]), "")})
            for stage in driver.CONTROLS:
                if illegal:
                    self.rejected(f"{stage}: expected only", self.semantics, illegal,
                                  **{stage: outputs(self.files[False], False)[stage]})
                else:
                    for name in OBLIGATIONS:
                        bad = raw[stage].replace(statements([name]), "")
                        self.rejected(f"{stage}: missing {name}", self.semantics, illegal, **{stage: bad})
            self.assertEqual(self.semantics(illegal), expected)

    def test_assumptions(self):
        for illegal in (False, True):
            files, raw = self.files[illegal], outputs(self.files[illegal], illegal)
            expected = self.semantics(illegal)

            def changed(module, name, text):
                names = k05_externs.reports(files[module])
                reports = [text if key == name else report(key) for key in names]
                head = raw[module][:re.search(r"^(Axioms:|Closed )", raw[module], re.M).start()]
                return {module: head + "".join(reports)}

            full, site, closed = report("linked_entry"), report("site_call"), verifier.CLOSED + "\n"
            for module, name, text in [
                ("Trap", "linked_entry", full.replace(f"ext7 : {TYPES['ext7']}\n", "")),
                ("Trap", "linked_entry", full + "functional_extensionality_dep : Prop\n"),
                ("Trap", "linked_entry", full.replace("ext7 :", "read_mem_ :")),
                ("Trap", "linked_entry", full.replace("ext7 :", "ext8 :")),
                ("Trap", "linked_entry", closed),
                ("Trap", "active_trap", full),
                ("Trap", "site_call", site.replace("plat_term_write", "plat_term_read")),
                ("Trap", "saved_values", site),
                ("Replies", "carry", site),
                ("Entry", "two_steps", closed),
            ]:
                self.rejected(f"{module}/{name}: unknown, duplicate or missing assumptions",
                              self.semantics, illegal, **changed(module, name, text))
            for text in ("", closed + closed):
                self.rejected("Trap: incomplete direct assumptions", self.semantics, illegal,
                              **changed("Trap", "linked_entry", text))
            if not illegal:
                self.rejected("Required/linked_word_is_ecall: unknown", self.semantics, illegal,
                              Required=report("ecall_cause_required") + site + statements(OBLIGATIONS))
            self.assertEqual(self.semantics(illegal), expected)

    def test_closed_reports_and_exports(self):
        for illegal in (False, True):
            raw = outputs(self.files[illegal], illegal)
            good, expected = raw["Universal"], self.semantics(illegal)
            self.assertEqual(expected["exported_arguments"]["saved_values"], ["ext1"])
            entry = exported("Universal", ["linked_entry"])
            for bad, reason in (
                (good.removesuffix(verifier.CLOSED + "\n"), "incomplete closed reports"),
                (good + verifier.CLOSED + "\n", "incomplete closed reports"),
                (good.removesuffix(verifier.CLOSED + "\n") + "Axioms:\next0 : bool\n", "incomplete closed reports"),
                (good.replace(entry, ""), "Universal: missing exports"),
                (good.replace("Universal.through_entry\n", "Trap.through_entry\n"), "Universal: missing exports"),
                (good.replace(entry, entry.replace(" plat_term_read", "")), "wrong binding: linked_entry"),
                (good.replace(entry, entry.replace("ext3 ext4", "ext4 ext3")), "exported arguments: linked_entry"),
                (good.replace("Arguments three_calls (valid_reservation ", "Arguments three_calls ("),
                 "wrong binding: three_calls"),
                (good.replace("Arguments through_entry (valid_reservation ", "Arguments through_entry ("),
                 "external not quantified: through_entry"),
            ):
                self.assertNotEqual(bad, good)
                self.rejected(reason, self.semantics, illegal, Universal=bad)
            if not illegal:
                good = raw["UniversalRequired"]
                for bad, reason in (
                    (good.replace(verifier.CLOSED + "\n", "", 1), "UniversalRequired: incomplete closed"),
                    (good.replace("Riscv.UniversalRequired.ecall", "Riscv.Universal.ecall"),
                     "UniversalRequired: missing exports"),
                    (good.replace("(valid_reservation ", "("), "not quantified: ecall_cause_required"),
                ):
                    self.rejected(reason, self.semantics, illegal, UniversalRequired=bad)
            self.assertEqual(self.semantics(illegal), expected)

    def test_one_trial(self):
        for kind, case, other in (("proof", "ecall", "illegal"), ("mutation", "illegal", "ecall"),
                                  ("restore", "ecall", "illegal")):
            good = self.trial(kind)
            self.assertEqual(good["case"], case)
            self.rejected(f"linked instruction is {other}", self.trial, kind, case=other)
            self.rejected("compiled input differs from Lean extraction", self.trial, kind, linked=b"other")

            def change(pattern, new):
                def edit(log):
                    result = re.sub(pattern, new, log, count=1, flags=re.M)
                    self.assertNotEqual(result, log)
                    return result
                return edit

            for pattern, new, reason in (
                (r"\Z", "Traceback (most recent call last):\n", "unrelated errors"),
                (r"\Z", "Error: unrelated\n", "unrelated errors"),
                (r"^trial_root .*\n", "", "expected exactly one match"),
                (r"^cwd=build/k06 (.*)Trap.v$", r"cwd=build/k06 \1Replies.v", "Trap: missing or wrong command"),
                (r"^Replies exit=.*\n", "", "Trap: missing or wrong command"),
                (r"^Trap exit=0", "Trap exit=124", "Trap: unexpected exit 124"),
                (r"^(Trap exit=.* log_bytes=)\d+", r"\g<1>0", "Trap: missing or wrong command"),
                (r"^(Trap exit=.* sha256=).{64}", r"\g<1>" + "0" * 64, "Trap: stage digest"),
                (r"^cwd=build/k06 .*Replies.v\n(.*\n)*?Replies exit=.*\n", "", "incomplete stage sequence"),
                (r"^.{64} proof/k06/trap.s$", "0" * 64 + " proof/k06/trap.s", "wrong pinned or generated"),
                (r"^.{64} build/k06/Trap.v\n", "", "wrong pinned or generated"),
                (r"^.{64} build/k05/Linked.v$", "0" * 64 + " build/k05/Linked.v", "wrong pinned or generated"),
                (r"^(.{64} build/k06/Trap.vo\n)", r"\1\1", "duplicate artifact: build/k06/Trap.vo"),
                (r"^trial seconds=.*\n", "", "expected exactly one match"),
                (r"peak_rss_bytes=\d+", "peak_rss_bytes=0", "missing or over-budget resource"),
                (r"^ +10  maximum resident set size\n", "", "expected exactly one match"),
            ):
                self.rejected(reason, self.trial, kind, edit=change(pattern, new))
            self.rejected("missing or over-budget resource", self.trial, kind, samples=SAMPLES | {"rss_samples": 0})
            self.assertEqual(self.trial(kind), good)
        # An object left by a rejected obligation is not a rejection.
        self.rejected("wrong pinned or generated artifacts", self.trial, "mutation",
                      edit=lambda log: log.replace("cwd=", "a" * 64 + " build/k06/Required.vo\ncwd=", 1))

    def test_comparison(self):
        trials = {name: self.trial(name) for name in ("proof", "mutation", "restore")}
        verifier.compare(trials)
        proof, mutation = trials["proof"], trials["mutation"]

        def ids(phase, name, pin="0" * 64):
            return {"identities": trials[phase]["identities"] | {name: pin}}

        def rerun(phase, stage):
            return {"stages": [s | {"sha256": "0"} if s["name"] == stage else s for s in trials[phase]["stages"]]}

        clean = proof["identities"]
        for phase, change, reason in [
            *(("mutation", ids("mutation", name), f"unexpected mutation: \\['{name}'\\]") for name in (
                "build/k05/Entry.vo", "build/k06/Replies.vo", "build/k06/Trap.v", "build/k06/Required.v",
                "build/universal/UniversalRequired.v", "build/k06/New.vo")),
            ("mutation", ids("mutation", "build/k06/Trap.vo", clean["build/k06/Trap.vo"]), "unexpected mutation"),
            ("mutation", {"artifacts": mutation["artifacts"] | {"trap.o": proof["artifacts"]["trap.o"]}},
             "unexpected image artifacts"),
            ("mutation", {"direct_reports": {}}, "mutation changed direct_reports"),
            ("mutation", {"exported_arguments": {}}, "mutation changed exported_arguments"),
            ("mutation", rerun("mutation", "Replies"), "unexpected mutation transcripts"),
            ("mutation", {"candidate_sha256": "other"}, "changed candidate_sha256"),
            ("restore", {"workdir": proof["workdir"]}, "reused trial copy"),
            ("restore", {"case": "illegal"}, "restore changed case"),
            ("restore", {"artifacts": mutation["artifacts"]}, "restore changed artifacts"),
            ("restore", {"observations": mutation["observations"]}, "restore changed observations"),
            ("restore", {"direct_reports": mutation["direct_reports"]}, "restore changed direct_reports"),
            ("restore", {"combined_closed": 0}, "restore changed combined_closed"),
            ("restore", ids("restore", "build/k06/Trap.vo"), "restore changed \\['build/k06/Trap.vo'\\]"),
            ("restore", rerun("restore", "Trap"), "restore changed transcripts \\['Trap'\\]"),
        ]:
            self.rejected(reason, verifier.compare, trials | {phase: trials[phase] | change})
        verifier.compare(trials)


class Evidence(unittest.TestCase):
    def test_fixed_inputs(self):
        inputs = {name: [verifier.digest(verifier.ROOT / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        changed = [sha(b"changed"), 420]
        for name in verifier.PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed pinned input: " + name):
                verifier.check_inputs(inputs | {name: changed})
        for name in ("tools/k06.py", "tools/test_k06_verify.py", "evidence/K0.6.md"):
            verifier.check_inputs(inputs | {name: changed})
            missing = {key: value for key, value in inputs.items() if key != name}
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing K0.6 inputs"):
                verifier.check_inputs(missing)

    def test_finished_record_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            packet = verifier.packet(verifier.plan(verifier.ROOT), "K0.6")
            inputs = {"candidate": ["abc", 420]}
            good = dict(step="K0.6", kind="mutation", argv=["driver"], inputs=inputs, state="finished",
                        exit_code=1, started=1, finished=2, python=sys.version, log_sha256=sha(b"output"))

            def audit(text=packet, mode=0o600, **updates):
                (root / "packet.md").write_text(text)
                (root / "output.log").write_bytes(b"output")
                record = {key: value for key, value in (good | updates).items() if value is not None}
                (root / "trial.json").write_text(json.dumps(record))
                for item in root.iterdir():
                    item.chmod(mode)
                return verifier.record(root, "mutation", ["driver"], inputs, 1)

            self.assertEqual(audit(), good)
            unfinished, identity = "expected a finished trial for this step", "trial identity or exit"
            for change, reason in (
                (dict(step="K0.5"), unfinished), (dict(state="harness_error"), unfinished),
                (dict(exit_code=True), unfinished), (dict(finished=None), unfinished),
                (dict(kind="proof"), identity), (dict(exit_code=0), identity), (dict(exit_code=2), identity),
                (dict(argv=["other"]), identity), (dict(python="other"), identity),
                (dict(log_sha256="0" * 64), "trial log digest mismatch"),
                (dict(inputs={"candidate": ["abc", 384]}), "changed trial inputs"),
                (dict(finished=1802), "trial time limit"), (dict(text="other"), "wrong packet"),
                (dict(mode=0o644), "private evidence required"),
            ):
                with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                    audit(**change)
            self.assertEqual(audit(), good)


if __name__ == "__main__":
    unittest.main()
