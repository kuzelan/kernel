"""The stage recheck with a synthetic model and reports. These tests run no prover."""

from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from k03_verify import sha
import k05_externs
import k1_externs as universal
import k1_image
import k1_recheck as recheck
import k1_rocq
import k1_slot
import k11_rocq
from test_k05_verify import MODEL
from test_k09_verify import LINKED as LOAD
from test_k10_verify import LINKED as TIMER


class Sources(unittest.TestCase):
    @patch.object(k05_externs, "MODEL", sha(MODEL))
    def test_all_reports_and_the_same_fixed_obligations(self):
        prior = universal.PRIOR
        files = prior.driver.sources(LOAD[None], TIMER[None])
        earlier = prior.driver.universal.generate(MODEL, files)
        added = k11_rocq.add(k1_rocq.add(k1_slot.add(prior, None), None), None)
        linked = [k1_image.expected_rocq("normal", image) for image in k1_slot.IMAGES.values()]
        sources = added.driver.sources(LOAD[None], TIMER[None], *linked)
        generated = universal.generate(MODEL, sources)
        for key in prior.driver.RESTATED:
            self.assertEqual(generated[key], earlier[key])
        body, after = generated["Universal"].split("End K05Externals.\n")
        loads, section = body.split("Section K05Externals.")
        self.assertIn("From Stdlib Require NArith ZArith List.", loads)
        self.assertNotRegex(section, r"\bRequire Import\b|#\[export\]|Print Assumptions")
        self.assertIn("Import rv64d_types (Read_plain, Write_plain, Exception).", section)
        self.assertIn("#[local] Instance role_eq", section)
        self.assertIn("Lemma k1_result_bind ", section)
        self.assertIn("Definition k1_unlocked ", section)
        self.assertIn("Lemma result_bind ", sources["Slots"])
        used = re.findall(r"^  @existT Type \(fun T => T\) _ \(@(\w+)\)", after, re.M)
        direct = set(added.dependencies([], None)) - set(sum(prior.driver.RESTATED.values(), ()))
        for name in universal.FIXED:
            direct.difference_update(k05_externs.reports(sources[name]))
        self.assertCountEqual(used, map(universal.rename, direct))
        inhabitants = ["witness_" + k for k in k05_externs.inventory(MODEL)]
        self.assertEqual(k05_externs.reports(after), ["every_proof", *inhabitants])
        with self.assertRaisesRegex(ValueError, "Slots: missing imports"):
            universal.generate(MODEL, sources | {"Slots": "From K1 Require Import Switch.\n"})
        with patch.object(universal, "K1", (*universal.K1, "Final")), \
                patch.dict(universal.FIXED, {"Final": ("switch_done", "switch_installs")}):
            separate = universal.generate(MODEL, sources | {"Final": "Theorem assured : True.\n"})["Universal"]
            self.assertNotIn("Theorem assured", separate)
            self.assertEqual(separate.count("About switch_done."), 1)
            self.assertEqual(separate.count("About switch_installs."), 1)

    def test_fixed_file_rebinds_the_union_in_model_order(self):
        source = """From K1 Require Import Later.
Theorem assured : forall s, unlocked s -> ready s.
Proof. exact later. Qed.
Print Assumptions assured.
Check assured.
"""
        model = {"one": ": nat", "unused": ": nat", "two": ": bool"}
        with patch.dict(universal.FIXED, {"Final": ("ready", "later")}):
            text = universal.restate("Final", source, model, {"ready": ["two"], "later": ["one"]})
        self.assertIn("Variable one : nat.\nVariable two : bool.\n", text)
        self.assertNotIn("unused", text)
        self.assertNotIn("witness_", text)
        self.assertIn("Definition ready := @Universal.ready\n  two.", text)
        self.assertIn("Definition later := @Universal.later\n  one.", text)
        self.assertIn("Theorem assured : forall s, k1_unlocked s -> ready s.", text)
        self.assertIn("About assured.\nPrint Assumptions assured.", text)

    @patch.object(universal, "K1", ("Later",))
    def test_the_library_probe_also_checks_new_files(self):
        libraries = "Require Import rv64d_types.\nFrom Stdlib Require List.\n"
        files = {"Later": "Inductive Choice := First | Second.\nLemma result_bind : True.\n"}

        def probe(name, text):
            self.assertIn("From Stdlib Require List.", text)
            self.assertNotIn("rv64d_types", text)
            self.assertIn("Locate k1_result_bind.", text)
            return "".join("No object of basename " + key + "\n" for key in ("Choice", "First", "k1_result_bind"))

        with self.assertRaisesRegex(ValueError, "library names: .*Second"):
            recheck.check_names(files, [], libraries, probe)
        with self.assertRaisesRegex(ValueError, "used before: .*Choice"):
            recheck.check_names(files, ["Definition Choice := 0."], libraries, probe)


class Arguments(unittest.TestCase):
    def test_every_function_of_a_direct_report_is_an_argument(self):
        direct = {"result_bind": set(), "store_answers": {"match_reservation", "plat_term_write"}}
        taken = {"k1_result_bind": ["plat_term_read"], "store_answers": ["match_reservation", "plat_term_write"]}
        self.assertEqual(recheck.compare(direct, taken), 1)
        with self.assertRaisesRegex(ValueError, "store_answers: missing functions .*match_reservation"):
            recheck.compare(direct, taken | {"store_answers": ["plat_term_write"]})


if __name__ == "__main__":
    unittest.main()
