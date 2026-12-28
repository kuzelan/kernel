"""Focused tests of K0.10 image binding. test_k07_image tests the shared audit. The full proof uses the real links."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k10_image as image
from test_k07_image import BASES, image_log, line, synthetic_elf

USER = "93 02 a0 02 73 00 00 00 97 05 00 00 6f 00 00 00"
WORDS = {"normal": ("73 90 12 34", "6f 00 c0 00"), "drop": ("13 00 00 00", "6f 00 c0 00"),
         "early": ("73 90 12 34", "6f 00 40 00")}


def files(saved, skip):
    machine = (f"73 00 20 30 f3 92 02 34 f3 22 20 34 63 cc 02 00 f3 22 10 34 93 82 42 00 {saved} 13 05 30 12 {skip} "
               "b7 42 00 02 23 b0 52 00 f3 22 00 34 73 00 20 30")
    return {name: synthetic_elf(base, machine, USER) for name, base in BASES.items()}


class Binding(unittest.TestCase):
    def setUp(self):
        self.data = {case: files(*words) for case, words in WORDS.items()}
        pins = {name: {case: image.k07_image.sha(self.data[case][name]) for case in WORDS} for name in BASES}
        change = patch.dict(image.TIMER.elves, pins)
        change.start()
        self.addCleanup(change.stop)
        self.logs = {case: image_log(self.data[case], case, image.TIMER) for case in WORDS}

    def test_each_case_accepted_and_classified(self):
        for case, log in self.logs.items():
            self.assertEqual(image.audit_log(log, "lean", "zig")["case"], case)
        for case, changed in {"drop": [(4120, 0x73, 0x13), (4121, 0x90, 0), (4122, 0x12, 0), (4123, 0x34, 0)],
                              "early": [(4130, 0xc0, 0x40)]}.items():
            for name in BASES:
                pairs = zip(self.data["normal"][name], self.data[case][name], strict=True)
                self.assertEqual([(i, a, b) for i, (a, b) in enumerate(pairs) if a != b], changed)

    def test_other_files_rejected(self):
        log, other = self.logs["normal"], self.logs["early"]
        for old, new, reason in (
            # Both changes at once, and a jump back to the start.
            (line(log, "disk high "), "disk high " + files("13 00 00 00", "6f 00 40 00")["high"].hex(), "payload"),
            (line(log, "disk high "), "disk high " + files("73 90 12 34", "6f f0 1f fe")["high"].hex(), "payload"),
            (line(log, "disk high "), line(other, "disk high "), "disk identity of high"),
            (line(log, "artifact timer.o "), line(other, "artifact timer.o "), "object identity"),
            (line(log, "rocq "), line(other, "rocq "), "Rocq module"),
            ("[2147483682,192,5,4130]", "[2147483682,64,5,4130]", "image lookup of linked"),
            ("[2147483700]", "[2147483700,0,5,null]", "image lookup of linked"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.assertIn(old, log)
                image.audit_log(log.replace(old, new, 1), "lean", "zig")


if __name__ == "__main__":
    unittest.main()
