"""The audit of K1.8's linked files, with made-up files. The full proof uses the real ones."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k1_image as image


def files(words):
    """Three files with these words in the place where the audit looks for them, and other bytes around them."""
    code = b"".join(word.to_bytes(4, "little") for word in words)
    return {file: bytes(start) + code + b"end" for file, (start, *_) in image.PARTS.items()}


def words(case):
    return [image.CHANGES[case].get(n, word) for n, word in enumerate(image.WORDS)]


def log_of(case, disk):
    with redirect_stdout(StringIO()):
        binding = "".join(image.k04.bind(name, disk[f"{name}.elf"]) for name in image.BASES)
    lines = image.transcript(case, disk, binding, "lean", "zig")
    return "".join(re.sub(r"^(stage \S+ 0)$", r"\1 0.010000", line) + "\n" for line in lines)


def line(log, prefix):
    return next(text for text in log.splitlines() if text.startswith(prefix))


class Audit(unittest.TestCase):
    def setUp(self):
        normal = files(image.WORDS)
        change = patch.dict(image.PARTS, {file: (start, len(normal[file]), image.sha(normal[file]))
                                          for file, (start, *_) in image.PARTS.items()})
        change.start()
        self.addCleanup(change.stop)
        self.logs = {case: log_of(case, files(words(case))) for case in image.CHANGES}

    def test_each_case_is_found_from_the_bytes(self):
        for case, log in self.logs.items():
            found = image.audit_log(log, "lean", "zig")
            self.assertEqual((found["case"], found["SlotFiles.v"]), (case, image.sha(image.linked_from_log(log))))
            probes = {name: image.expected_probe(case, name) for name in image.BASES}
            self.assertEqual(image.rocq_input(probes), image.expected_rocq(case))

    def test_other_files_are_refused(self):
        both, more = words("lane"), files(image.WORDS)
        both[10] = image.CHANGES["blind"][10]
        for name, disk, reason in (
                ("two controls", files(both), "other instructions"),
                ("one file of another case", more | {"high.elf": files(words("early"))["high.elf"]}, "different"),
                ("a byte before the code", more | {"linked.elf": b"x" + more["linked.elf"][1:]}, "identity of linked"),
                ("a longer file", more | {"slot.o": more["slot.o"] + b"x"}, "identity of slot.o")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                image.audit_log(log_of("normal", disk), "lean", "zig")

    def test_any_other_line_is_refused(self):
        log, other = self.logs["normal"], self.logs["blind"]
        for old, new in (
                (line(log, "rocq "), line(other, "rocq ")),
                (line(log, "probe high "), line(other, "probe high ")),
                (line(log, "artifact slot.o "), line(other, "artifact slot.o ")),
                ("'K1.linked_exact' depends on axioms: [propext", "'K1.linked_exact' depends on axioms: [sorryAx"),
                ("--defsym=base=0x80000000", "--defsym=base=0x80000004"),
                ("stage check 0 0.010000", "stage check 1 0.010000"),
                (line(log, "stage high-link") + "\n", ""), ("artifact SlotFiles.v", "warning\nartifact SlotFiles.v")):
            with self.subTest(new=new[:50]), self.assertRaises(ValueError):
                self.assertIn(old, log)
                image.audit_log(log.replace(old, new, 1), "lean", "zig")
        with self.assertRaisesRegex(ValueError, "expected None"):
            image.audit_log(log + "more\n", "lean", "zig")


if __name__ == "__main__":
    unittest.main()
