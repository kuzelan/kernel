"""Exercise the K0.3 verifier. Optionally audit five saved trial directories."""

import argparse
from contextlib import nullcontext
import copy
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

V = runpy.run_path(str(Path(__file__).with_name("k03_verify.py")))
SAVED = None
CACHE = None
EXERCISE_SUPERVISION = False


class SupervisionTests(unittest.TestCase):
    def test_nested_session_and_reparenting(self):
        rows = {10: (1, 10, 42, b"a"), 11: (10, 11, 99, b"b"), 9: (1, 9, 80, b"outside")}
        groups = {}
        known = V["family"](rows, 10, {}, groups)
        self.assertEqual(set(known), {10, 11})
        del rows[11]
        rows[12] = (1, 11, 77, b"orphan")
        self.assertEqual(set(V["family"](rows, 10, known, groups)), {10, 12})
        rows[11] = (1, 11, 3, b"new group reusing PID")
        self.assertEqual(set(V["family"](rows, 10, known, groups)), {10})

    def test_worker_before_setsid(self):
        group = os.getpgrp()
        worker = group + 10
        rows = {group: (1, group, 4, b"supervisor"), worker: (group, group, 2, b"new worker")}
        groups = {}
        self.assertEqual(V["family"](rows, worker, {}, groups), {worker: b"new worker"})
        self.assertEqual(groups, {})

    def test_nested_storage(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            sub = root / "build"
            sub.mkdir()
            self.assertEqual(V["storage_roots"]([root, sub, root]), [root])

    def test_wrong_x5_rejection(self):
        values = ("Some (false, 5, 42, 2147483652, 0)",) * 2 + ("Some (4, 2147483648, 44040979, 4)",)
        evaluations = "".join(f"     = {v}\n     : option X\n" for v in values)
        prefix = evaluations + V["MARK"] + '\nFile "./Step.v", line 686, characters 4-15:\nError: '
        for diagnostic in ['Unable to unify "6" with "42".', 'syntax error\nUnable to unify "42" with "5".']:
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(ValueError, "wrong rejection"):
                V["observations"]({"Step": prefix + diagnostic}, bytes.fromhex("1303a002"), True, [])


class ReplayTests(unittest.TestCase):
    def test_main_summary_files(self):
        combined = ["proof", "mutation", "restore"]
        mapping = dict(witness="proof", proof="proof", mutation="mutation", restore="restore", replay="restore")
        completed = dict(base="fixture", inputs={}, candidate_sha256="candidate", frozen_requirement_sha256="frozen",
                         cache="cache", trials={}, checks={}, storage_roots=[], change_through_restore_seconds=1)
        for three in (False, True):
            for outcome in ("matched", "early", "partial"):
                with self.subTest(three=three, outcome=outcome), tempfile.TemporaryDirectory() as directory:
                    root = Path(directory).resolve()
                    expected = dict(schema="k03-verification-v2" if three else "k03-verification-v1")
                    if three:
                        expected.update(plan="three-build", trial_kinds=combined, obligations=mapping)
                    progress = {}
                    if outcome == "matched":
                        progress = completed
                        expected["status"] = "matched"
                    else:
                        expected.update(status="failed", error="ValueError: fixture failure")
                        if outcome == "partial":
                            progress = dict(trials={}, checks={"pins": {"exit_code": 0}},
                                            current={"kind": "proof" if three else "witness", "wrapper_status": 1})
                    expected.update(progress)

                    def fixture_verify(cache, extra, archive, summary, trial_plan):
                        summary.update(progress)
                        if outcome != "matched":
                            raise ValueError("fixture failure")

                    main = V["main"]
                    argv = ["k03_verify.py", str(root)] + (["--three-build"] if three else [])
                    git = mock.Mock()
                    git.run.return_value.returncode = 0
                    git.check_output.return_value = b""
                    environment = dict(__file__=str(root / "tools/k03_verify.py"), verify=fixture_verify,
                                       subprocess=git)
                    failure = self.assertRaisesRegex(ValueError, "fixture failure") if outcome != "matched" else nullcontext()
                    with (mock.patch.dict(main.__globals__, environment), mock.patch.object(Path, "cwd", return_value=root),
                          mock.patch.object(sys, "argv", argv), mock.patch.object(sys, "platform", "darwin"),
                          mock.patch("os.umask"), mock.patch("signal.signal"), mock.patch("builtins.print"), failure):
                        main()
                    report, = (root / ".evidence").glob("verify-k03-*/summary.json")
                    self.assertEqual(json.loads(report.read_bytes()), expected)

    def test_plans(self):
        full = ("witness", "proof", "mutation", "restore", "replay")
        combined = ("proof", "mutation", "restore")
        for short, kinds in [(False, full), (True, combined)]:
            summary = V["plan"](short)
            self.assertEqual(summary["trial_kinds"], kinds)
            self.assertEqual(summary["schema"], "k03-verification-v2" if short else "k03-verification-v1")
            expected = dict(zip(full, ("proof", "proof", "mutation", "restore", "restore") if short else full))
            self.assertEqual(summary["obligations"], expected)
            for kind in kinds:
                flags = ["--mutate"] if kind == "mutation" else []
                if kind in combined:
                    flags.append("--universal")
                argv = V["command"](kind, "cache")
                self.assertEqual(argv[3], kind)
                self.assertEqual(argv[argv.index("cache") + 1:], flags)

    def test_stage_inventory(self):
        def stage(name):
            return f"cwd=. fixture\n{name} exit=0 seconds=1 log_bytes=0 sha256={V['sha'](b'')}\n".encode()
        direct = b"".join(stage(n) for n in V["STAGES"])
        proof = direct + stage("externs") + stage("Universal")
        V["unpack_stages"](direct, "witness")
        V["unpack_stages"](proof, "proof")
        with self.assertRaisesRegex(ValueError, "output length crosses command boundary"):
            V["unpack_stages"](b"cwd=. extra\n" + proof, "proof")
        for damaged in (direct, proof[:-12], proof + stage("extra"), proof + b"cwd=. unfinished\n",
                        proof.replace(stage("Replay"), b""), proof.replace(stage("Step"), stage("Step") * 2)):
            with self.subTest(tail=damaged[-60:]), self.assertRaises(ValueError):
                V["unpack_stages"](damaged, "proof")

    def test_wrong_marker_before_rejection(self):
        values = ("Some (false, 5, 42, 2147483652, 0)",) * 2 + ("Some (4, 2147483648, 44040979, 4)",)
        display = "".join(f"     = {v}\n     : option X\n" for v in values)
        for module, line in [("Step", 686), ("Universal", 122536)]:
            guard = "guarded_exact_sites\n  : P\n" if module == "Universal" else ""
            context = "\nIn environment\nX : Prop\n" if module == "Universal" else " "
            report = (display + guard + V["MARK"] + f'\nFile "./{module}.v", line {line}, characters 4-15:\n'
                      + 'Error:' + context + 'Unable to unify "42" with "5".\n')
            word = bytes.fromhex("1303a002")
            V["observations"]({module: report}, word, True, [])
            with self.subTest(module=module), self.assertRaisesRegex(ValueError, "fixed x5 marker"):
                V["observations"]({module: report.replace("x5 result", "x6 result")}, word, True, [])
            trigger = f"     = {values[-1]}\n     : option X\n"
            late = report.replace(trigger, f"expected {values[-1]}\n") + trigger
            with self.subTest(module=module), self.assertRaisesRegex(ValueError, "trigger after marker"):
                V["observations"]({module: late}, word, True, [])

    def test_three_build_comparisons(self):
        clean = {"first.o": bytes(64) + b"\x93\x02", "first.elf": bytes(4096) + b"\x93\x02"}
        changed = {name: data[:-2] + b"\x13\x03" for name, data in clean.items()}
        sources = {f"build/k03/{name}.v": "source" for name in ("Step", "Lifted", "Guard", "Replay")}
        proof = dict(workdir="a", artifacts={**sources, "build/universal/Universal.vo": "object"},
                     stages=[dict(name=n, sha256=n) for n in ("link", "Replay", "Step", "Universal")])
        mutation = dict(workdir="b", artifacts=sources)
        restore = copy.deepcopy(proof)
        restore["workdir"] = "c"
        restore["stages"][0]["sha256"] = "new link time"
        compare = V["compare_trial"]
        compare("proof", proof, clean, {}, {})
        compare("mutation", mutation, changed, {"proof": proof}, clean)
        trials = {"proof": proof, "mutation": mutation}
        compare("restore", restore, clean, trials, clean)
        with self.assertRaisesRegex(ValueError, "outside rd"):
            compare("mutation", mutation, {**changed, "first.o": b"X" + changed["first.o"][1:]},
                    {"proof": proof}, clean)
        with self.assertRaisesRegex(ValueError, "changed proof"):
            compare("mutation", dict(mutation, artifacts={**sources, "build/k03/Step.v": "other"}),
                    changed, {"proof": proof}, clean)
        with self.assertRaisesRegex(ValueError, "reused disposable"):
            compare("restore", dict(restore, workdir="b"), clean, trials, clean)
        with self.assertRaisesRegex(ValueError, "artifact mismatch"):
            compare("restore", dict(restore, artifacts={**sources, "build/universal/Universal.vo": "drift"}),
                    clean, trials, clean)
        for index in (1, 2, 3):
            damaged = copy.deepcopy(restore)
            damaged["stages"][index]["sha256"] = "drift"
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "transcript mismatch"):
                compare("restore", damaged, clean, trials, clean)


class ProcessFixture(unittest.TestCase):
    def test_timeout_reaps_new_session(self):
        with tempfile.TemporaryDirectory() as name:
            tmp = Path(name).resolve()
            pidfile = tmp / "nested.pid"
            nested = "import time; time.sleep(30)"
            wrapper = ("import subprocess, sys, pathlib; "
                       "p = subprocess.Popen([sys.executable, '-I', '-c', sys.argv[2]], start_new_session=True); "
                       "pathlib.Path(sys.argv[1]).write_text(str(p.pid)); p.wait()")
            with self.assertRaisesRegex(ValueError, "wall limit"):
                V["supervise"]([sys.executable, "-I", "-c", wrapper, str(pidfile), nested], tmp, [tmp],
                               tmp / "fixture.log", time.monotonic() + 1.5, {})
            with self.assertRaises(ProcessLookupError):
                os.kill(int(pidfile.read_text()), 0)


class SavedTrialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = {}
        cls.raw = {}
        cls.logs = {}
        cls.images = {}
        packet = V["sha"](subprocess.check_output(["./dev", "packet", "K0.3"]))
        inputs = json.loads((SAVED[0] / "trial.json").read_bytes())["inputs"]
        cls.externals = re.findall(r"^Axiom (\w+) ", (CACHE / "checked/full/rv64d.v").read_text(), re.M)
        for kind, run in zip(V["KINDS"], SAVED, strict=True):
            result, images = V["audit"](run, kind, CACHE, inputs, packet, int(kind == "mutation"), cls.externals)
            V["compare_trial"](kind, result, images, cls.results, cls.images.get("witness"))
            cls.results[kind], cls.images[kind] = result, images
            cls.logs[kind] = (run / "output.log").read_bytes()
            cls.raw[kind], _ = V["unpack_stages"](cls.logs[kind], kind)

    def test_five_records(self):
        self.assertEqual(sum(len(result["stages"]) for result in self.results.values()), 61)

    def test_embedded_stage_digest(self):
        damaged = self.logs["proof"].replace(b"Recovered all 12", b"Recovered all 13", 1)
        with self.assertRaisesRegex(ValueError, "stage digest"):
            V["unpack_stages"](damaged, "proof")

    def test_wrong_tuple_rejection_location_or_guard(self):
        original = self.raw["mutation"]
        for module, old, new in [
            ("Replay", "Some (false, 5, 42", "Some (false, 42, 6"),
            ("Universal", "44040979, 4)", "0, 4)"),
            ("Universal", "guarded_exact_sites\n", "guarded_other_sites\n"),
            ("Universal", "line 122536", "line 122535"),
            ("Step", "Error: Unable", "Error: unrelated error\nUnable"),
        ]:
            with self.subTest(module=module, damaged=old), self.assertRaises(ValueError):
                raw = {**original, module: original[module].replace(old, new, 1)}
                V["observations"](raw, bytes.fromhex("1303a002"), True, self.externals)

    def test_wrong_mutant_combined_source(self):
        # Rebind both enclosing hashes. All compiler outputs remain original.
        original = SAVED[2]
        with tempfile.TemporaryDirectory() as name:
            run = Path(name)
            record = json.loads((original / "trial.json").read_bytes())
            log = self.logs["mutation"]
            pin = (V["UNIVERSAL_MUTANT"] + " Universal.v").encode()
            self.assertEqual(log.count(pin), 1)
            old_stage = self.raw["mutation"]["externs"].encode()
            new_stage = old_stage.replace(pin, (V["UNIVERSAL_CLEAN"] + " Universal.v").encode())
            log = log.replace(old_stage, new_stage)
            log = log.replace(V["sha"](old_stage).encode(), V["sha"](new_stage).encode())
            record["log_sha256"] = V["sha"](log)
            packet = (original / "packet.md").read_bytes()
            for filename, data in [("output.log", log), ("trial.json", json.dumps(record).encode()),
                                   ("packet.md", packet)]:
                path = run / filename
                path.write_bytes(data)
                path.chmod(0o600)
            with self.assertRaisesRegex(ValueError, "unexpected combined source digest"):
                V["audit"](run, "mutation", CACHE, record["inputs"], V["sha"](packet), 1, self.externals)

    def test_changed_dependency_or_export(self):
        raw = dict(self.raw["proof"])
        raw["Config"] = raw["Config"].replace("valid_reservation :", "plat_term_read :")
        with self.assertRaisesRegex(ValueError, "assumptions differ"):
            V["direct_reports"](raw, False, self.externals)
        raw["Universal"] = raw["Universal"].replace("(get_16_random_bits riscv_f16Add", "(other riscv_f16Add", 1)
        with self.assertRaisesRegex(ValueError, "parameter order"):
            V["observations"](raw, bytes.fromhex("9302a002"), False, self.externals)

    def test_restored_object_drift(self):
        result = copy.deepcopy(self.results["restore"])
        result["artifacts"]["build/k03/Step.vo"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "artifact mismatch"):
            V["compare_trial"]("restore", result, self.images["restore"],
                               {k: v for k, v in self.results.items() if k in ("witness", "proof", "mutation")},
                               self.images["witness"])


def load_tests(loader, tests, pattern):
    suites = [loader.loadTestsFromTestCase(SupervisionTests), loader.loadTestsFromTestCase(ReplayTests)]
    if SAVED:
        suites.append(loader.loadTestsFromTestCase(SavedTrialTests))
    if EXERCISE_SUPERVISION:
        suites.append(loader.loadTestsFromTestCase(ProcessFixture))
    return unittest.TestSuite(suites)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--saved-runs", type=Path, nargs=5, metavar="DIR",
                        help="witness, proof, mutation, restore, replay directories in order")
    parser.add_argument("--exercise-supervision", action="store_true",
                        help="run a bounded process-tree cleanup fixture on the verification host")
    args = parser.parse_args()
    EXERCISE_SUPERVISION = args.exercise_supervision
    if bool(args.cache) != bool(args.saved_runs):
        parser.error("supply both --cache and --saved-runs")
    CACHE = args.cache.resolve() if args.cache else None
    SAVED = args.saved_runs
    unittest.main(argv=[sys.argv[0]], verbosity=2)

