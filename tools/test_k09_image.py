"""Focused tests of K0.9 image binding. test_k07_image tests the shared audit. The full proof uses the real links."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k09_image as image
from test_k07_image import BASES, image_log, line, synthetic_elf

USER = "97 02 00 00 03 a5 82 00 7a da 0d 60"
WORD = {"deny": "13 03 c0 01", "allow": "13 03 d0 01"}


def files(word):
    machine = f"97 12 00 00 93 d2 22 00 93 82 f2 1f 73 90 02 3b {word} 73 10 03 3a f3 23 00 3b 73 2e 00 3a 73 00 20 30"
    return {name: synthetic_elf(base, machine, USER) for name, base in BASES.items()}


class Binding(unittest.TestCase):
    def setUp(self):
        self.data = {case: files(word) for case, word in WORD.items()}
        pins = {name: {case: image.k07_image.sha(self.data[case][name]) for case in WORD} for name in BASES}
        change = patch.dict(image.LOAD.elves, pins)
        change.start()
        self.addCleanup(change.stop)
        self.logs = {case: image_log(self.data[case], case, image.LOAD) for case in WORD}

    def test_each_case_accepted_and_classified(self):
        for case, log in self.logs.items():
            self.assertEqual(image.audit_log(log, "lean", "zig")["case"], case)
        for name in BASES:
            pairs = zip(self.data["deny"][name], self.data["allow"][name], strict=True)
            self.assertEqual([(i, a, b) for i, (a, b) in enumerate(pairs) if a != b], [(4114, 0xc0, 0xd0)])

    def test_other_files_rejected(self):
        log, other = self.logs["deny"], self.logs["allow"]
        write = files("13 03 e0 01")["high"]  # permission 0x1e
        moved = self.data["deny"]["high"].copy()
        moved[8200] ^= 1  # another word at U+8
        for old, new, reason in (
            (line(log, "disk high "), "disk high " + write.hex(), "payload"),
            (line(log, "disk high "), "disk high " + moved.hex(), "payload"),
            (line(log, "disk high "), line(other, "disk high "), "disk identity of high"),
            (line(log, "artifact window.o "), line(other, "artifact window.o "), "object identity"),
            (line(log, "rocq "), line(other, "rocq "), "Rocq module"),
            ("[2147483666,192,5,4114]", "[2147483666,208,5,4114]", "image lookup of linked"),
            ("[2147483684]", "[2147483684,0,5,null]", "image lookup of linked"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.assertIn(old, log)
                image.audit_log(log.replace(old, new, 1), "lean", "zig")


if __name__ == "__main__":
    unittest.main()
