"""Synthetic K0.11 verifier controls. No Lean process and no source mutation in these tests."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k11_verify as verifier
from k11_verify import driver, sha

EARLIER = "missing mie result=K02.Result.insufficient\n'K02.entry_exact' does not depend on any axioms\n"


def report(name, axioms):
    return f"'K11.{name}' " + (f"depends on axioms: [{axioms}]\n" if axioms else "does not depend on any axioms\n")


def output(control=None):
    if control:
        return EARLIER + report("matched_checked", "propext") + driver.rejection(driver.source(control))
    rows = [report(name, axioms) for axioms, group in verifier.AXIOMS.items() for name in group.split()]
    return EARLIER + "".join(rows)


def judge(text, control=None):
    return verifier.semantics(text, control, driver.source(control))


@mock.patch.object(verifier, "EARLIER", sha(EARLIER.encode()))
class Output(unittest.TestCase):
    def test_accepted(self):
        self.assertEqual(len(judge(output())["axioms"]), 94)
        self.assertEqual(judge(output("match"), "match")["axioms"], {"matched_checked": "propext"})

    def test_clean_changes(self):
        good = output()
        for before, after in [
                (report("accepted_split", ""), ""),
                (report("accepted_split", ""), report("accepted_split", "") * 2),
                (report("accepted_split", ""), report("accepted_split", "sorryAx")),
                (report("Example.boots", "propext"), report("Example.boots", "propext, Lean.ofReduceBool")),
                ("K11.shared_free", "K11.shared_fred")]:
            self.assertEqual(good.count(before), 1)
            with self.assertRaises(ValueError):
                judge(good.replace(before, after))
        for text in (output("match"), good + driver.rejection(driver.source("match")), "x\n" + good,
                     good.replace("'K11.", "x\n'K11.", 1), good + "x\n", good + "x"):
            with self.assertRaises(ValueError):
                judge(text)

    def test_control_changes(self):
        good = output("match")
        for before, after in [
                ("is false", "is undecided"), ("proved that", "failed for"), (":2: error", ":3: error"),
                ("Case.six", "Case.seven"), ("GrantsFormed", "Shape"),
                (report("matched_checked", "propext"), ""),
                (report("matched_checked", "propext"), report("matched_checked", "propext, sorryAx"))]:
            self.assertIn(before, good)
            with self.assertRaises(ValueError):
                judge(good.replace(before, after), "match")
        line = str(driver.rejected_at(driver.source("match")))
        for text in (output(), good.replace(line, str(int(line) - 9)), good + "error: another\n"):
            with self.assertRaises(ValueError):
                judge(text, "match")


class Source(unittest.TestCase):
    def test_control_changes_one_line(self):
        shared = "\n".join(Path(name).read_text() for name in (*driver.EARLIER, driver.SHARED))
        rows = [(a, b) for a, b in zip(shared.splitlines(), driver.source("match").splitlines(), strict=True) if a != b]
        self.assertEqual(rows, [tuple(line.rstrip("\n") for line in driver.CONTROLS["match"])])
        self.assertTrue(driver.source().startswith(shared))

    def test_inputs(self):
        inputs = {name: (verifier.PINS.get(name, ""), 0o644) for name in verifier.REQUIRED}
        verifier.check_inputs(inputs)
        for name in verifier.REQUIRED:
            with self.assertRaises(ValueError):
                verifier.check_inputs({key: value for key, value in inputs.items() if key != name})
        for name in verifier.PINS:
            with self.assertRaises(ValueError):
                verifier.check_inputs(inputs | {name: ("0" * 64, 0o644)})


class Comparison(unittest.TestCase):
    def test_trials(self):
        trial = dict(candidate_sha256="c", packet_sha256="p", axioms={"a": ""},
                     identities={"Checked": "1"}, stages=[{"sha256": "o"}])
        trials = {name: deepcopy(trial) | {"workdir": name} for name in ("proof", "match", "restore")}
        trials["match"].update(identities={"Checked": "2"}, axioms={})
        verifier.compare_all(trials)
        for name, change in [("restore", {"workdir": "proof"}), ("restore", {"candidate_sha256": "d"}),
                             ("match", {"candidate_sha256": "d"}), ("match", {"packet_sha256": "q"}),
                             ("match", {"identities": {"Checked": "1"}}),
                             ("restore", {"identities": {"Checked": "2"}}), ("restore", {"axioms": {}}),
                             ("restore", {"stages": [{"sha256": "x"}]})]:
            with self.assertRaises(ValueError):
                verifier.compare_all(trials | {name: trials[name] | change})


if __name__ == "__main__":
    unittest.main()
