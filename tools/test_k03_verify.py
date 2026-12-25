"""Exercise the K0.3 verifier. Optionally audit five saved trial directories."""

import argparse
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
    suites = [loader.loadTestsFromTestCase(SupervisionTests)]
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

