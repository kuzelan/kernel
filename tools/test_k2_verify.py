"""The K2 verifier with made-up trials. No proof is checked in these tests."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import digest
import k05_externs
import k1_verify
import k2_rocq
import k2_verify


class Verifier(unittest.TestCase):
    def test_pinned_files_and_names(self):
        files = {f"proof/k2/{name}.v" for name in k2_rocq.THEOREMS}
        self.assertLessEqual(k1_verify.PINS.items(), k2_verify.PINS.items())
        self.assertEqual(k2_verify.PINS.keys() - k1_verify.PINS.keys(),
                         {"docs/k2-manifest.md", "docs/k2-check.md", *files})
        inputs = {name: [digest(Path(name)), 420] for name in k2_verify.REQUIRED}
        with patch.object(k1_verify.k12_verify, "preflight", return_value=inputs), \
                patch.object(k1_verify.k03_pins, "verify"), tempfile.TemporaryDirectory() as cache:
            k2_verify.preflight(Path(cache), Path("lean"))
            for name in ("proof/k2/Writer.v", "docs/k2-check.md", "proof/k2/HostCheck.v"):
                with patch.dict(inputs, {name: ["0" * 64, 420]}), \
                        self.assertRaisesRegex(ValueError, f"changed pinned input: {name}"):
                    k2_verify.preflight(Path(cache), Path("lean"))
            with patch.dict(inputs):
                del inputs["proof/k2/Parser.v"]
                with self.assertRaisesRegex(ValueError, "missing inputs: .*Parser.v"):
                    k2_verify.preflight(Path(cache), Path("lean"))
            read = Path.read_text
            with patch.object(Path, "read_text", lambda p: "Lemma address_width : True." if p.name == "Parser.v"
                              else read(p)), self.assertRaisesRegex(ValueError, "used before: .*address_width"):
                k2_verify.preflight(Path(cache), Path("lean"))

    def test_full_run_compares_the_counts_before_check(self):
        parser = ("overlong", "zerofill", "unmeasured", "rerouted", "overmapped")
        host = ("padding", "understated", "gapless", "overrun", "unpinned", "shortslot")
        controls = ("whitewash", *parser, *host)
        self.assertEqual(set(controls), k2_rocq.CONTROLS.keys())
        order = ("proof", *controls, "match", "width", "vector", "unchecked", "blind", "restore", "recheck")
        self.assertEqual(tuple(k2_verify.PHASES), order)
        self.assertEqual(k2_verify.PHASES["proof"], ("K2.3", "proof"))
        self.assertEqual(k2_verify.PHASES["restore"], ("K2.3", "restore"))
        for step, names in (("K2.1", ("whitewash",)), ("K2.2", parser), ("K2.3", host)):
            for name in names:
                self.assertEqual(k2_verify.PHASES[name], (step, "mutation"))
        count = sum(len(k05_externs.reports(text)) for text in k2_rocq.sources(None).values())

        def phase(name, tools, inputs, *, phases, fresh):
            self.assertIs(phases, k2_verify.PHASES)
            self.assertEqual(fresh, name == "proof")
            proofs = dict.fromkeys(k2_verify.MODULES - set(k2_verify.ABSENT.get(name, ())), "key object")
            proofs.update(dict.fromkeys(k1_verify.REACHED.get(name, ()), "changed"))
            return dict(proofs=proofs, result=["", f"{earlier if name == 'recheck' else 10 + count} reports"])

        with tempfile.TemporaryDirectory() as tmp, patch.object(k2_verify, "ROOT", Path(tmp)), \
                patch.object(k1_verify, "run_phase", phase), patch.object(k2_verify.subprocess, "run") as check, \
                patch.object(k2_verify, "snapshot", return_value={}), redirect_stdout(io.StringIO()):
            (Path(tmp) / ".evidence").mkdir()
            for earlier in (9, 11, 10 + count):
                with self.assertRaisesRegex(ValueError, f"plus {count} closed K2 reports"):
                    k2_verify.full([], {})
            check.assert_not_called()
            earlier = 10
            k2_verify.full([], {})
            self.assertEqual(check.call_args.args, (["./dev", "check"],))


if __name__ == "__main__":
    unittest.main()
