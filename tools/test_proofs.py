"""The proof store with a stand-in for Rocq. No proof is checked in these tests."""

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proofs
import k1_rocq
import k1_slot
import k11_rocq
import k12_verify
import k2_verify

# Its objects depend on the source and on the imported objects, as Rocq's do.
ROCQ = f"""#!{sys.executable} -I
import hashlib, pathlib, re, sys, time
path = pathlib.Path(sys.argv[-1])
source = path.read_text()
needs = [pathlib.Path(name + ".vo") for name in re.findall(r"^Require (\\w+)", source, re.M)]
if sys.argv[1] == "dep":
    for need in needs:
        if not need.exists():
            print("Warning: not found", need, file=sys.stderr)
    print(path.with_suffix(".vo"), "x.glob:", path, *needs, "/bin/rocqworker")
elif "Fail" in source:
    sys.exit("Error: rejected")
else:
    time.sleep(5 * ("Hang" in source))
    data = source.encode() + b"".join(need.read_bytes() for need in needs)
    path.with_suffix(".vo").write_text(hashlib.sha256(data).hexdigest())
    print("checked", path.stem, time.time() if "Unsteady" in source else "")
"""
FILES = {"A": "one\n", "B": "Require A\n", "C": "Require B\n", "D": "two\n"}
STEP = SimpleNamespace(CONTROLS={"break": ("C",)}, rejection=None)  # each test sets its own


class Trial:
    def run(self, name, argv, cwd, allow_rejection):
        done = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if done.returncode and not allow_rejection:
            raise ValueError(done.stdout)
        return done.returncode, done.stdout


class Order(unittest.TestCase):
    def test_files_in_import_order_and_what_each_control_leaves_out(self):
        k2 = ["Outline", "Writer", "Examples", "Parser", "RoundTrip", "OneImage", "HostCheck"]
        order = [*k11_rocq.MODULES, "Config", *k1_rocq.THEOREMS, *k2, *k12_verify.step(None).MODULES[1:],
                 *k1_slot.THEOREMS]
        self.assertEqual(set(order), k2_verify.MODULES)
        for control in (None, *k2_verify.ABSENT):
            driver = proofs.step(control).driver
            files = driver.sources(*[b""] * len(driver.IMAGES))
            broken = driver.CONTROLS.get(control, ())
            accepted = [name for name in files if name not in broken]
            self.assertEqual(accepted, [name for name in order if name not in k2_verify.ABSENT.get(control, ())])
            expected = k2
            if control in ("match", "unchecked"):
                expected = []
            elif control == "whitewash":
                expected = k2[:2]
            elif control in ("overlong", "zerofill", "unmeasured", "rerouted", "overmapped"):
                expected = k2[:4]
            self.assertEqual([name for name in files if name in k2], expected)


class Store(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        self.root = Path(tmp.name).resolve()
        self.store, self.rocq = self.root / "store", self.root / "rocq"
        self.store.mkdir()
        self.rocq.write_text(ROCQ)
        self.rocq.chmod(0o700)

    def build(self, files=FILES, control=None, base="tools", fresh=False, flags=()):
        """One build in a fresh copy, as a trial makes it."""
        STEP.rejection = mock.Mock()
        copy = Path(tempfile.mkdtemp(dir=self.root))
        (copy / "build").mkdir()
        os.chdir(copy)
        with redirect_stdout(io.StringIO()):
            return proofs.build(STEP, files, control, lambda name: (
                Path("build"), [self.rocq, "c", "-q", *flags, name + ".v"]), base, self.store, Trial(), fresh)

    def test_unchanged_proofs_are_loaded(self):
        first, compiled = self.build()
        self.assertEqual(compiled, list(FILES))
        objects = {path.name: path.read_bytes() for path in Path("build").glob("*.vo")}
        second, compiled = self.build()
        self.assertEqual((second, compiled), (first, []))
        self.assertEqual({path.name: path.read_bytes() for path in Path("build").glob("*.vo")}, objects)

    def test_a_change_reaches_its_dependants_only(self):
        self.build()
        for changed, reached in [({"B": "Require A\nnew\n"}, ["B", "C"]), ({"D": "three\n"}, ["D"]),
                                 ({"A": "new\n"}, ["A", "B", "C"])]:
            self.assertEqual(self.build(FILES | changed)[1], reached)
        self.assertEqual(self.build()[1], [])

    def test_other_tools_or_flags_load_nothing(self):
        self.build()
        self.assertEqual(self.build(base="other tools")[1], list(FILES))
        self.assertEqual(self.build(flags=["-other"])[1], list(FILES))

    def test_damaged_entries_are_refused(self):
        self.build()
        one, two = list(self.store.iterdir())[:2]
        for name in ("proof.vo", "output.log"):
            good = (one / name).read_bytes()
            (one / name).write_bytes(good + b"x")
            for fresh in (False, True):
                with self.assertRaisesRegex(ValueError, "damaged entry"):
                    self.build(fresh=fresh)
            (one / name).write_bytes(good)
        shutil.rmtree(one)
        shutil.copytree(two, one)
        with self.assertRaisesRegex(ValueError, "damaged entry"):
            self.build()

    def test_a_rejected_proof_is_not_stored(self):
        self.build()
        broken = FILES | {"C": "Require B\nFail\n"}
        outputs, compiled = self.build(broken, "break")
        self.assertEqual((list(outputs), compiled), (["A", "B", "D"], ["C"]))
        STEP.rejection.assert_called_once_with("break", "C", broken["C"], 1, "Error: rejected\n")
        self.assertEqual(len(list(self.store.iterdir())), len(FILES))
        with self.assertRaisesRegex(ValueError, "rejected"):
            self.build(broken)
        with self.assertRaisesRegex(ValueError, "object despite rejection"):
            self.build(FILES | {"C": "Require B\nharmless\n"}, "break")
        with self.assertRaisesRegex(ValueError, "leaves this proof valid"):
            self.build(FILES | {"D": "three\n"}, "break")
        self.assertEqual(self.build()[1], [])

    def test_a_fresh_build_has_to_repeat_the_stored_results(self):
        self.build()
        self.assertEqual(self.build(fresh=True)[1], list(FILES))
        unsteady = {"A": "Unsteady\n"}
        self.build(unsteady)
        self.assertEqual(self.build(unsteady)[1], [])
        with self.assertRaisesRegex(ValueError, "another result"):
            self.build(unsteady, fresh=True)

    def test_an_interrupted_write_leaves_no_entry(self):
        with mock.patch.object(Path, "rename", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
            self.build()
        self.assertEqual(self.build()[1], list(FILES))

    def test_the_tools_digest_covers_every_pin(self):
        os.chdir(self.root)

        def digest(*pins):
            with mock.patch.object(proofs.k03, "prepare", lambda *_: print(*pins, sep="\n")):
                with redirect_stdout(io.StringIO()):
                    return proofs.prepare(self.root)

        self.assertEqual(digest("aa rocq", "bb model"), digest("aa other/rocq", "bb model"))
        self.assertNotEqual(digest("aa rocq", "bb model"), digest("aa rocq", "cc model"))

    def test_own_assumptions_are_refused(self):
        for line in ("Axiom plat_term_write : False.", "Admitted.", "#[bypass_check(guard)]", "Unset  Guard\nChecking.",
                     'Set Warnings "-declaration-outside-section".'):
            with self.assertRaisesRegex(ValueError, "assumes something"):
                self.build({"A": line})
        self.build({"A": "(* Checking *) Print Assumptions one."})

    def test_an_apostrophe_cannot_hide_a_missing_report(self):
        with self.assertRaisesRegex(ValueError, "apostrophe"):
            self.build({"A": "Theorem one : True.\nTheorem one' : False.\nPrint Assumptions one."})
        self.build({"A": "Theorem one (w w' : nat) : w = w'."})

    def test_an_unknown_import_is_refused(self):
        with self.assertRaisesRegex(ValueError, "unresolved imports"):
            self.build({"B": "Require A\n"})

    def test_a_stuck_file_is_stopped_and_not_stored(self):
        self.addCleanup(signal.signal, signal.SIGALRM, signal.signal(signal.SIGALRM, proofs.stuck))
        with mock.patch.object(proofs, "STUCK", 1), self.assertRaisesRegex(RuntimeError, "does not refute its proof"):
            self.build({"A": "Hang\n"})
        self.assertEqual(list(self.store.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
