"""The audit of K1's linked files, with made-up files. The full proof uses the real ones."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k1_image as image
from k1_image import SLOT, SWITCH, COMMIT


def files(words, routine=SLOT):
    """Three files with these words in the place where the audit looks for them, and other bytes around them."""
    code = b"".join(word.to_bytes(4, "little") for word in words)
    return {file: bytes(start) + code + b"end" for file, (start, *_) in routine.parts.items()}


def words(case, routine=SLOT):
    return [routine.changes[case].get(n, word) for n, word in enumerate(routine.words)]


def log_of(case, disk, routine=SLOT):
    with redirect_stdout(StringIO()):
        binding = "".join(image.k04.bind(name, disk[f"{name}.elf"]) for name in routine.bases)
    lines = image.transcript(case, disk, binding, "lean", "zig", routine)
    return "".join(re.sub(r"^(stage \S+ 0)$", r"\1 0.010000", line) + "\n" for line in lines)


def line(log, prefix):
    return next(text for text in log.splitlines() if text.startswith(prefix))


class Audit(unittest.TestCase):
    def logs(self, routine):
        normal = files(routine.words, routine)
        change = patch.dict(routine.parts, {file: (start, len(normal[file]), image.sha(normal[file]))
                                            for file, (start, *_) in routine.parts.items()})
        change.start()
        self.addCleanup(change.stop)
        return {case: log_of(case, files(words(case, routine), routine), routine) for case in routine.changes}

    def test_each_case_is_found_from_the_bytes(self):
        for routine in (SLOT, SWITCH, COMMIT):
            for case, log in self.logs(routine).items():
                found = routine.audit_log(log, "lean", "zig")
                self.assertEqual(found["case"], case)
                self.assertEqual(found[routine.FILES.name], image.sha(image.linked_from_log(log)))
                probes = {name: image.expected_probe(case, name, routine) for name in routine.bases}
                self.assertEqual(image.rocq_input(probes, routine), image.expected_rocq(case, routine))

    def test_switch_layout_is_changed_only_in_the_template(self):
        binding = "52 bytes 4044 0x87dfffcc List.range 54"
        source = image.checked(binding, SWITCH)
        self.assertTrue(source.startswith(image.checked(binding).split(b"namespace K1")[0]))
        self.assertIn(binding.encode(), source)
        self.assertIn(b"List.range 132", source)
        self.assertIn(b"0x87dfff7c 3964", source)
        self.assertIn(b"List.range 134).map (0x87dfff7b", source)
        template = (image.ROOT / "proof/k1/Image.lean").read_bytes()
        for old, _, _ in SWITCH.edits:
            with patch.object(Path, "read_bytes", return_value=template + old), self.assertRaisesRegex(
                    ValueError, "unexpected count"):
                image.checked(binding, SWITCH)

    def test_switch_needs_its_own_entry_and_high_base(self):
        log = self.logs(SWITCH)["normal"]
        for option in ("-e switch_window ", "--defsym=base=0x87dfff7c "):
            self.assertEqual(log.count(option), 2 if option.startswith("-e") else 1)
            with self.assertRaisesRegex(ValueError, "transcript"):
                SWITCH.audit_log(log.replace(option, "", 1), "lean", "zig")

    def test_commit_wraps_the_same_switch_at_both_bases(self):
        self.assertEqual(COMMIT.words[22:], SWITCH.words)
        self.assertEqual(image.code("accrue", COMMIT)[88:], image.code("retained", SWITCH))
        source = image.checked("", COMMIT)
        for text in (b"List.range 220", b"0x87dfff24 3876", b"List.range 222).map (0x87dfff23"):
            self.assertIn(text, source)
        log = self.logs(COMMIT)["normal"]
        self.assertEqual(log.count("-e commit_window "), 2)
        with self.assertRaisesRegex(ValueError, "transcript"):
            COMMIT.audit_log(log.replace("commit_window", "switch_window", 1), "lean", "zig")

    def test_other_files_are_refused(self):
        self.logs(SLOT)
        both, more = words("lane"), files(SLOT.words)
        both[10] = SLOT.changes["blind"][10]
        for name, disk, reason in (
                ("two controls", files(both), "other instructions"),
                ("one file of another case", more | {"high.elf": files(words("early"))["high.elf"]}, "different"),
                ("a byte before the code", more | {"linked.elf": b"x" + more["linked.elf"][1:]}, "identity of linked"),
                ("a longer file", more | {"slot.o": more["slot.o"] + b"x"}, "identity of slot.o")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                image.audit_log(log_of("normal", disk), "lean", "zig")

    def test_any_other_line_is_refused(self):
        logs = self.logs(SLOT)
        log, other = logs["normal"], logs["blind"]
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
