"""Synthetic verifier controls. No compiler or source mutation in these tests."""

from contextlib import redirect_stdout
from io import StringIO
from itertools import product
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_image
import k05_verify as verifier
from k05 import observations, rejection
from k05_externs import CHECK
from k05_verify import driver, pins, universal


FIELDS = ("pc_before instr_info_fetch_privilege fetch_trigger_reentrance instbits pre_dispatch "
          "pc_after privilege_after x5 x6 minstret mcycle mtime mip mstatus post_dispatch "
          "delegatee target retbool event_count").split()


def transcript(mutate=False, change=None):
    priv = 3 if mutate else 0
    rows = []
    for pending in [0, 128]:
        first = [2147483648, 3, 1, 807403635, 0, 2147487744, priv, 5, 6, 0, 17, 0, 128,
                 8589934720, 0, 3, 2147483652, 0, (155 if mutate else 158) - (2 if pending else 0)]
        second = [2147487744, priv, int(mutate), 44040851, 0, 2147487748, priv, 42, 6, 1, 17, 0,
                  128, 8589934720, 0, 3, 2147483652, 0, 58 if mutate else 57]
        if change is not None and pending == change[0]:
            _, call, field = change
            values = (first, second)[call]
            index = FIELDS.index(field)
            # In particular try T for the second PC, U for the target and a delivered interrupt.
            wrong = {"pc_before": 2147483652, "target": 2147487744, "instbits": 44040852, "x5": 5,
                     "instr_info_fetch_privilege": 3, "privilege_after": 3, "event_count": 56}
            alternate = wrong.get(field)
            values[index] = values[index] ^ 1 if alternate in (None, values[index]) else alternate
        rows.append("     = [" + ";\n        ".join(map(str, [pending, *first, *second])) + "]\n     : list Z\n")
    return "".join(rows)


class Observations(unittest.TestCase):
    def test_distinguishing_controls(self):
        for mutate in (False, True):
            good = transcript(mutate)
            expected = observations(good, mutate)
            for pending, call, field in product((0, 128), (0, 1), FIELDS):
                with self.subTest(mutate=mutate, pending=pending, call=call, field=field):
                    bad = transcript(mutate, (pending, call, field))
                    with self.assertRaisesRegex(ValueError, f"mip {pending} call {call} {field}:"):
                        observations(bad, mutate)
            self.assertEqual(observations(good, mutate), expected)

    def test_mutation_success_is_required(self):
        for mutate in (True, False):
            good = transcript(mutate)
            expected = observations(good, mutate)
            self.assertEqual(expected[0]["calls"][1]["instr_info_fetch_privilege"], 3 if mutate else 0)
            for bad in ("", good + good, good.replace(";\n        17", "", 1),
                        good.replace("     = [128", "     = [0"), transcript(not mutate)):
                with self.subTest(mutate=mutate), self.assertRaises(ValueError):
                    observations(bad, mutate)
                self.assertEqual(observations(good, mutate), expected)

    def test_only_named_rejection(self):
        for module in ("Check", "UniversalCheck"):
            env = "" if module == "Check" else "\nIn environment\nplat_term_write : mword 8 -> M unit\n"
            good = (f'File "./{module}.v", line 5, characters 35-46:\nError:{env}'
                    ' Unable to unify "Some User" with "Some Machine".\n')
            rejection(module, CHECK, 1, good)
            for status, bad in [(0, good), (2, good), (1, ""), (1, good + good), (1, good + "crash"),
                                (1, good.replace("line 5", "line 3")), (1, good.replace("Machine", "User")),
                                (1, good.replace("Unable to unify", "Syntax error"))]:
                with self.subTest(module=module, status=status), self.assertRaises(ValueError):
                    rejection(module, CHECK, status, bad)


# A non-alphabetic model order with unused arguments between active ones.
ACTIVE = ["valid_reservation", "plat_term_write", "get_16_random_bits", "cancel_reservation",
          *(f"ext{i}" for i in range(69))]
ALL = [ACTIVE[0], *sorted(verifier.UNUSED), *ACTIVE[1:]]
TYPES = {name: "unit" if i % 2 else "bool" for i, name in enumerate(ALL)}
MODEL = "".join(f"Axiom {name} : {TYPES[name]}.\n" for name in ALL).encode()
LINKED = b"Definition linked0 := 115.\n"


class Sources(unittest.TestCase):
    def test_only_initial_mpp_changes(self):
        clean = driver.sources(LINKED, False)
        changed = driver.sources(LINKED, True)
        original = "Definition machine_return : bool := false."
        alternate = "Definition machine_return : bool := true."
        self.assertEqual(clean["Entry"], (verifier.ROOT / "proof/k05/Entry.v").read_text())
        self.assertEqual(clean["Entry"].splitlines().count(original), 1)
        self.assertEqual(clean["Check"], CHECK)
        self.assertEqual(changed, clean | {"Entry": clean["Entry"].replace(original, alternate, 1)})
        self.assertEqual(driver.sources(LINKED, False), clean)

    @patch.object(universal, "MODEL", verifier.sha(MODEL))
    def test_universal_arguments_and_inhabitants(self):
        files = driver.sources(LINKED, False)
        generated = universal.generate(MODEL, files)
        body, after = generated["Universal"].split("End K05Externals.")
        control = generated["UniversalCheck"]
        variables = r"^Variable (\w+) : (\w+)\."
        witnesses = r"^Definition witness_(\w+) : (\w+)\."
        self.assertEqual(re.findall(variables, body, re.M), list(TYPES.items()))
        self.assertNotIn("Axiom ", body)
        self.assertFalse(re.findall(witnesses, body, re.M))
        self.assertEqual(re.findall(witnesses, after, re.M), list(TYPES.items()))
        reports = re.findall(r"^Print Assumptions witness_(\w+)\.", after, re.M)
        self.assertEqual([name for name in reports if name in TYPES], ALL)
        self.assertEqual(re.findall(variables, control, re.M), [(name, TYPES[name]) for name in ACTIVE])
        self.assertIn("@Universal.actual_second_privilege\n  " + " ".join(ACTIVE) + ".", control)
        self.assertNotIn("witness_", control)
        self.assertIn(CHECK[CHECK.index("Theorem "):CHECK.index("Print Assumptions")], control)
        for bad, reason in [
            (files | {"Check": CHECK.replace("Some User", "Some Machine")}, "fixed user assertion"),
            (dict(reversed(files.items())), "import order"),
            (files | {"Entry": files["Entry"] + "Print Assumptions two_steps.\n"}, "duplicate assumption"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                universal.generate(MODEL, bad)
        self.assertEqual(universal.generate(MODEL, files), generated)


def assumption_report(name):
    if name in {"try_step", "execute_first", "execute_second", "two_steps", "witness_retired",
                "user_mode_required", "cut_first", "cut_second"}:
        deps = ACTIVE
    elif name in {"active_first", "active_second"}:
        deps = ACTIVE[1:]  # valid_reservation is absent
    elif name in {"initial_profile", "hpm_dispatch", "counter_aliases", "boundaries"}:
        deps = ["get_16_random_bits"]
    elif name == "mret_redirect":
        deps = ["cancel_reservation"]
    elif name == "fetch_sites":
        deps = ["plat_term_write"]
    else:
        return "Closed under the global context\n"
    return "Axioms:\n" + "".join(f"{dep} : {TYPES[dep]}\n" for dep in deps)


def proof_output(files, mutate):
    def exports(module, names, closed):
        arguments = " ".join(ACTIVE)
        text = "".join(f"Arguments {n} ({arguments})%_function_scope\n"
                       f"Expands to: Constant Riscv.{module}.{n}\n" for n in names)
        return text + "Closed under the global context\n" * closed

    outputs = {"image": "rocq " + LINKED.hex() + "\n"}
    count = len(ALL)
    for module in ("Config", "Linked", "Effects", "Fixture", "Entry"):
        names = re.findall(r"^Print Assumptions (\w+)\.", files[module], re.M)
        count += len(names)
        outputs[module] = "".join(map(assumption_report, names))
    results = transcript(mutate) + "two_steps\n  : Prop\nwitness_retired\n  : Prop\n"
    outputs["Entry"] += results
    names = ["try_step", "two_steps", "witness_retired", "actual_second_privilege"]
    outputs["Universal"] = results + exports("Universal", names, count)
    if mutate:
        for module in ("Check", "UniversalCheck"):
            line, proof = next((i, line) for i, line in enumerate(files[module].splitlines(), 1)
                               if "reflexivity." in line)
            start = proof.index("reflexivity")
            env = "" if module == "Check" else "\nIn environment\nplat_term_write : bool\n"
            outputs[module] = (f'File "./{module}.v", line {line}, characters {start}-{start+11}:\nError:{env}'
                               ' Unable to unify "Some User" with "Some Machine".\n')
    else:
        checked = "user_mode_required\n  : Prop\n"
        outputs["Check"] = assumption_report("user_mode_required") + checked
        outputs["UniversalCheck"] = exports("UniversalCheck", ["user_mode_required"], 1) + checked
    return outputs


def artifact_log(cache, files, mutate):
    ids = {sys.executable: verifier.digest(Path(sys.executable))}
    for folder, names in [
        (pins.SWITCH, "bin/rocq lib/coq lib/rocq-runtime"),
        (pins.GENERATED, "config.json riscv_extras.v rv64d_types.v rv64d.v"),
        (pins.CHECKED, "config.json riscv_extras.v rv64d_types.v Config.v Config.vo"),
    ]:
        for name in names.split():
            ids[cache / folder / name] = (pins.FILES | pins.TREES)[folder / name]
    for folder, names in [
        ("model", "rv64d.v rv64d.glob riscv_extras.vo rv64d_types.vo rv64d.vo"),
        ("universal", "riscv_extras.vo rv64d_types.vo"),
    ]:
        for name in names.split():
            ids[f"build/{folder}/{name}"] = pins.FILES[pins.CHECKED / name]
    for name, source in files.items():
        folder = "model" if name == "Config" else "universal" if name.startswith("Universal") else "k05"
        path = f"build/{folder}/{name}.v"
        ids[path] = verifier.sha(source.encode())
        if not (mutate and name in {"Check", "UniversalCheck"}):
            ids[path + "o"] = verifier.k03.CONFIG_VO if name == "Config" else verifier.sha(b"obj" + source.encode())
    return "".join(f"{pin} {name}\n" for name, pin in ids.items())


RESOURCE_LOG = ("trial seconds=1.12 peak_rss_bytes=10 sampled_storage_kib=100 build_kib=50\n"
                "   10  maximum resident set size\n")
SAMPLES = dict(outer_seconds=1.5, aggregate_storage_kib=100, sampled_rss_bytes=10,
               storage_samples=3, rss_samples=2)


def stage_log(raw, cache, lean, work, mutate):
    log = ""
    for name, output in raw.items():
        cwd, argv = driver.command(name, cache, lean, work)
        status = int(mutate and name in {"Check", "UniversalCheck"})
        log += f"cwd={cwd} " + " ".join(map(str, argv)) + "\n" + output
        log += (f"{name} exit={status} seconds=0.010000 log_bytes={len(output.encode())} "
                f"sha256={verifier.sha(output.encode())}\n")
    return log


class Replay(unittest.TestCase):
    def setUp(self):
        # Replace only the pins of the synthetic model and its generated sources.
        model = patch.object(universal, "MODEL", verifier.sha(MODEL))
        model.start()
        self.addCleanup(model.stop)
        self.files = {}
        for mutate in (False, True):
            files = driver.sources(LINKED, mutate)
            self.files[mutate] = files | universal.generate(MODEL, files)
        combined = {m: verifier.sha(f["Universal"].encode()) for m, f in self.files.items()}
        check = verifier.sha(self.files[False]["UniversalCheck"].encode())
        pins_patch = patch.multiple(verifier, UNIVERSAL=combined, UNIVERSAL_CHECK=check)
        pins_patch.start()
        self.addCleanup(pins_patch.stop)

    def test_artifact_inventory(self):
        cache = Path("/cache")
        files = self.files[True]
        log = artifact_log(cache, files, True)
        expected = verifier.identities(log, cache, files, True)
        entry = "build/k05/Entry.v"
        line = f"{expected[entry]} {entry}\n"
        for bad, reason in [
            (log.replace(line, ""), "wrong pinned or generated artifacts"),
            (log + line, "duplicate artifact: build/k05/Entry.v"),
            (log.replace(line, f"{verifier.sha(self.files[False]['Entry'].encode())} {entry}\n"),
             "wrong pinned or generated artifacts"),
            (log + "a" * 64 + " build/k05/Check.vo\n", "wrong pinned or generated artifacts"),
            (log + "b" * 64 + " build/universal/UniversalCheck.vo\n", "wrong pinned or generated artifacts"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                verifier.identities(bad, cache, files, True)
        self.assertEqual(verifier.identities(log, cache, files, True), expected)

    def test_direct_and_universal_checks(self):
        for mutate, files in self.files.items():
            raw = proof_output(files, mutate)
            expected = verifier.semantics(raw, files, MODEL, mutate)
            self.assertEqual(expected["external_arguments"], ACTIVE)
            # Keep the number of dependencies unchanged, substituting an unused name.
            for module, name, old, new in [
                ("Config", "try_step", "valid_reservation", "read_mem_"),
                ("Fixture", "hpm_dispatch", "get_16_random_bits", "plat_term_write"),
            ]:
                bad = raw[module].replace(old + " :", new + " :", 1)
                with self.assertRaisesRegex(ValueError, f"{module}/{name}: unknown, duplicate or missing assumptions"):
                    verifier.direct(raw | {module: bad}, files, ACTIVE, mutate)
            bad = raw["Universal"].replace(transcript(mutate), transcript(mutate, (0, 0, "mip")))
            with self.assertRaisesRegex(ValueError, "mip 0 call 0 mip:"):
                verifier.semantics(raw | {"Universal": bad}, files, MODEL, mutate)
            for module in ("Check", "UniversalCheck"):
                bad = raw[module].replace("Some Machine", "None") if mutate else ""
                reason = "expected only user_mode_required rejection" if mutate else "missing User check"
                with self.assertRaisesRegex(ValueError, f"{module}: {reason}"):
                    verifier.semantics(raw | {module: bad}, files, MODEL, mutate)
            self.assertEqual(verifier.semantics(raw, files, MODEL, mutate), expected)

    def phase(self, tmp, kind, linked=LINKED):
        mutate = kind == "mutation"
        cache, lean, work = tmp / "cache", tmp / "lean", tmp / ("kuzelan-trial-" + kind)
        files = self.files[mutate]
        raw = proof_output(files, mutate)
        log = f"trial_root {work}\n" + artifact_log(cache, files, mutate)
        log += stage_log(raw, cache, lean, work, mutate) + RESOURCE_LOG
        (tmp / "output.log").write_text(log)
        data = dict(kind=kind, exit_code=int(mutate), argv=[], started=1, finished=2,
                    log_sha256=verifier.sha(log.encode()))
        # Only the image audit is a stand-in. Exercise the real cross-check and all other stages.
        with patch.object(k05_image, "audit_log", return_value={"Linked.v": verifier.sha(linked)}):
            result = verifier.audit(tmp, data, tmp, cache, lean, SAMPLES)
        return result | {"candidate_sha256": "same"}

    def test_linked_source_mutation_and_restore(self):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            model = tmp / "cache" / pins.CHECKED / "rv64d.v"
            model.parent.mkdir(parents=True)
            model.write_bytes(MODEL)
            for name in ("trial.json", "packet.md"):
                (tmp / name).touch()
            trials = {name: self.phase(tmp, name) for name in ("proof", "mutation", "restore")}
            verifier.compare(trials)
            with self.assertRaisesRegex(ValueError, "compiled input differs from Lean extraction"):
                self.phase(tmp, "proof", linked=b"Definition linked0 := 116.\n")
            self.assertEqual(self.phase(tmp, "proof"), trials["proof"])
            for phase, key, value, reason in [
                ("mutation", "identities", trials["mutation"]["identities"] | {"build/k05/Fixture.v": "changed"},
                 "unexpected mutation: build/k05/Fixture.v"),
                ("mutation", "direct_reports", {}, "mutation changed dependencies"),
                ("restore", "identities", trials["mutation"]["identities"], "restore changed identities"),
                ("restore", "observations", trials["mutation"]["observations"], "restore changed observations"),
            ]:
                bad = trials[phase] | {key: value}
                with self.subTest(phase=phase, key=key), self.assertRaisesRegex(ValueError, reason):
                    verifier.compare(trials | {phase: bad})
            verifier.compare(trials)


class Evidence(unittest.TestCase):
    def test_each_source_reported_once(self):
        config = verifier.ROOT / "proof/k03/Config.v"
        entry = verifier.ROOT / "proof/k05/Entry.v"
        with redirect_stdout(StringIO()) as log:
            verifier.k03.identify(config, verifier.k03.CONFIG)  # As in k03.prepare.
            verifier.driver.check_source("Config", config, config.read_text())
            verifier.driver.check_source("Entry", entry, entry.read_text())
        self.assertEqual(log.getvalue().splitlines(),
                         [f"{verifier.digest(path)} {path}" for path in (config, entry)])
        with self.assertRaisesRegex(ValueError, "Config: wrong source"):
            verifier.driver.check_source("Config", config, "changed")

    def test_proof_and_spec_are_fixed_independently_of_status(self):
        inputs = {name: [verifier.digest(verifier.ROOT / name), 420] for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        changed = [verifier.sha(b"changed"), 420]
        for name in ("docs/k05-spec.md", "proof/k05/Entry.v", "proof/k05/Check.v", "proof/k05/Image.lean"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                verifier.check_inputs(inputs | {name: changed})
        decision = inputs | {"evidence/K0.5.md": changed}
        verifier.check_inputs(decision)
        self.assertNotEqual(verifier.candidate(decision), verifier.candidate(inputs))

    def test_finished_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            path = root / "trial.json"
            (root / "packet.md").write_text(verifier.packet(verifier.plan(verifier.ROOT), "K0.5"))
            (root / "output.log").write_bytes(b"output")
            inputs = {"candidate": ["abc", 420]}
            record = dict(step="K0.5", kind="mutation", argv=["driver"], inputs=inputs, state="finished",
                          exit_code=1, started=1, finished=2, python=sys.version, log_sha256=verifier.sha(b"output"))

            def audit(**updates):
                path.write_text(json.dumps(record | updates))
                for item in root.iterdir():
                    item.chmod(0o600)
                return verifier.record(root, "mutation", ["driver"], inputs, 1)

            self.assertEqual(audit(), record)
            for change in (dict(step="K0.3"), dict(kind="proof"), dict(state="harness_error"),
                           dict(exit_code=0), dict(exit_code=True), dict(argv=["other"]),
                           dict(log_sha256="wrong"), dict(inputs={"candidate": ["abc", 384]}),
                           dict(finished=1802)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    audit(**change)

    def test_missing_or_extra_stages(self):
        cache, lean, root = map(Path, ("/cache", "/lean", "/trial"))
        log = stage_log(dict.fromkeys(driver.STAGES, ""), cache, lean, root, True)
        verifier.stages(log.encode(), cache, lean, root, True)
        for bad in ("", log + log, log.replace("exit=1", "exit=0", 1),
                    log.replace("Entry.v", "Check.v"), log.replace("log_bytes=0", "log_bytes=1")):
            with self.assertRaises(ValueError):
                verifier.stages(bad.encode(), cache, lean, root, True)

    def test_missing_assumptions_and_arguments(self):
        text = ("Arguments proof (a b)%_function_scope\nExpands to: Constant Riscv.Universal.proof\n"
                "Closed under the global context\n")

        def audit(output):
            verifier.exports("Universal", output, ["proof"], ["a", "b"], 1)

        audit(text)
        for bad in (text.replace("a b", "b a"), text.replace("proof", "other"), text + "Axioms:\n",
                    text.split("Closed")[0], text + text):
            with self.assertRaises(ValueError):
                audit(bad)

    def test_resource_reports(self):
        log, samples = RESOURCE_LOG, SAMPLES
        verifier.resources(log, samples)
        for bad in ("", log + log, log.replace("bytes=10", f"bytes={verifier.RSS_LIMIT}"),
                    log.replace("build_kib=50", "build_kib=0")):
            with self.assertRaises(ValueError):
                verifier.resources(bad, samples)
        with self.assertRaises(ValueError):
            verifier.resources(log, samples | {"rss_samples": 0})


if __name__ == "__main__":
    unittest.main()
