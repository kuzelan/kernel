"""Focused tests of K0.6 image binding. The full proof uses the real link."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import struct
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k06_image as image

PROBE_U4 = {"ecall": "[2147487748,115,5,8196]", "illegal": "[2147487749,16,5,8197]"}


def synthetic_elf(word):
    # Minimal synthetic headers for this check only. No acceptance claim.
    data = bytearray(8552)
    struct.pack_into("<16sHHIQQQIHHHHHH", data, 0, b"\x7fELF\x02\x01\x01",
                     2, 243, 1, 0x80000000, 64, 8232, 0, 64, 56, 2, 64, 5, 4)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 4096, 0x80000000, 0x80000000, 8, 8, 4096)
    struct.pack_into("<IIQQQQQQ", data, 120, 1, 5, 8192, 0x80001000, 0x80001000, 8, 4096, 4096)
    for i, kind in enumerate([0, 1, 1, 8, 3]):
        data[8236 + 64*i] = kind
    data[4096:4104] = bytes.fromhex("73 00 20 30 73 90 02 34")
    data[8192:8196] = bytes.fromhex("93 02 a0 02")
    data[8196:8200] = bytes.fromhex(word)
    return data


ECALL = synthetic_elf("73 00 00 00")
ILLEGAL = synthetic_elf("73 10 00 c0")


def image_log(data, case):
    # Model the tool outputs from raw bytes and the two specified ranges.
    b, u = 0x80000000, 0x80001000
    records = [[5, 4096, b, 8, 8, 4096], [5, 8192, u, 8, 4096, 4096]]
    cells = []
    for address in range(b - 1, u + 4097):
        cell = [address]
        for flags, offset, base, length, size, _ in records:
            d = address - base
            if 0 <= d < size:
                cell += [data[offset + d], flags, offset + d] if d < length else [0, flags, None]
        cells.append(cell)
    probe = json.dumps([b, records, cells], separators=(",", ":"))
    linked = image.rocq_input(probe)
    with redirect_stdout(StringIO()) as disk:
        binding = image.k04.bind("linked", data)
    fixture = (image.ROOT / "proof/k06/Image.lean").read_bytes()
    source = image.k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    lines = [
        "command trap-assemble zig -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
        "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o trap.o trap.s",
        "stage trap-assemble 0 0.010000", f"artifact trap.o 632 {image.OBJECT[case]}",
        "command trap-link zig ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
        "--fatal-warnings --strip-all -T ../../proof/k06/trap.ld -o trap.elf trap.o",
        "stage trap-link 0 0.010000", f"artifact trap.elf 8552 {image.sha(data)}",
        disk.getvalue().rstrip(), "binding " + json.dumps(binding),
        f"artifact Checked.lean {len(source)} {image.sha(source)}",
        "command check lean -j1 -t0 -DwarningAsError=true Checked.lean",
    ]
    for module in ("K04", "K06"):
        for line in (image.ROOT / "proof" / module.lower() / "Image.lean").read_text().splitlines():
            if line.startswith("#print axioms "):
                name = line.split()[-1]
                closed = name in {"source_bound", "lookup_congr", "bounds"}
                report = "depends on axioms: [propext, Quot.sound]"
                report = "does not depend on any axioms" if closed else report
                lines.append(f"'{module}.{name}' {report}")
    lines.extend(["transcription " + json.dumps(list(data)), "probe " + probe, "stage check 0 0.010000",
                  "rocq " + linked.hex(), f"artifact Bytes.v {len(linked)} {image.sha(linked)}", ""])
    return "\n".join(lines)


def line(log, prefix):
    return next(x for x in log.split("\n") if x.startswith(prefix))


class Binding(unittest.TestCase):
    def setUp(self):
        pins = patch.dict(image.ELF, ecall=image.sha(ECALL), illegal=image.sha(ILLEGAL))
        pins.start()
        self.addCleanup(pins.stop)
        self.logs = {"ecall": image_log(ECALL, "ecall"), "illegal": image_log(ILLEGAL, "illegal")}

    def rejected(self, log, old, new, reason):
        with self.subTest(reason=reason, new=new[:60]):
            self.assertIn(old, log)
            with self.assertRaisesRegex(ValueError, reason):
                image.audit_log(log.replace(old, new, 1), "lean", "zig")

    def test_each_case_accepted_and_classified(self):
        for case, log in self.logs.items():
            with self.subTest(case=case):
                good = image.audit_log(log, "lean", "zig")
                self.assertEqual(good["case"], case)
                self.assertEqual(good["Bytes.v"], image.sha(image.linked_from_log(log)))

    def test_third_instruction(self):
        ebreak = synthetic_elf("73 00 10 00")
        log = self.logs["ecall"]
        self.rejected(log, line(log, "disk "), "disk linked " + ebreak.hex(), "third instruction at U\\+4")

    def test_cases_cannot_be_mixed(self):
        for case, other in (("ecall", "illegal"), ("illegal", "ecall")):
            log, wrong = self.logs[case], self.logs[other]
            good = image.audit_log(log, "lean", "zig")
            for prefix, reason in (
                ("disk ", "object identity"),
                ("artifact trap.o ", "object identity"),
                ("artifact trap.elf ", "disk identity"),
                ("binding ", "binding word"),
                ("transcription ", "expected transcription"),
                ("probe ", "image lookup"),
            ):
                self.rejected(log, line(log, prefix), line(wrong, prefix), reason)
            rocq = image.linked_from_log(wrong)
            swapped = log.replace(line(log, "rocq "), "rocq " + rocq.hex())
            with self.assertRaisesRegex(ValueError, "byte1[23] at 0x8000100[45]"):
                image.audit_log(swapped, "lean", "zig")
            self.assertEqual(image.audit_log(log, "lean", "zig"), good)

    def test_changed_observations(self):
        for case, log in self.logs.items():
            good = image.audit_log(log, "lean", "zig")
            padded = (ECALL if case == "ecall" else ILLEGAL).copy()
            padded[2048] = 1  # padding, outside both load segments
            report = "'K06.linked_exact' depends on axioms: [propext, Quot.sound]"
            for old, new, reason in (
                (line(log, "disk "), "disk linked " + padded.hex(), "disk identity"),
                ("[2147483652,115,5,4100]", "[2147483652,115,6,4100]", "image lookup"),
                (PROBE_U4[case], PROBE_U4[case].replace("21474877", "21474878"), "image lookup"),
                ("[2147487752,0,5,null]", "[2147487752,0,5,8200]", "image lookup"),
                ("[2147483656]", "[2147483656,0,5,null]", "image lookup"),
                ("[2147483647]", "[2147483647,0,5,null]", "image lookup"),
                ("[2147491840]", "[2147491840,0,5,null]", "image lookup"),
                (report, report[:-1] + ", Classical.choice]", "expected 'K06.linked_exact'"),
                (report, "'K06.linked_exact' does not depend on any axioms", "expected 'K06.linked_exact'"),
                ("'K06.bounds' does not depend on any axioms", "'K06.bounds' depends on axioms: [propext]",
                 "expected 'K06.bounds'"),
                (report + "\n", "", "expected 'K06.linked_exact'"),
            ):
                self.rejected(log, old, new, reason)
            self.assertEqual(image.audit_log(log, "lean", "zig"), good)

    def test_relocation_or_changed_physical_address(self):
        self.assertEqual(image.disk_payload(ECALL)[0], "ecall")
        for offset, value, reason in (
            (145, 0x20, "load header at 120"),  # second p_paddr
            (8236 + 64*3, 4, "unexpected section type"),  # SHT_RELA
            (4100, 0x13, "payload"),
        ):
            changed = ECALL.copy()
            changed[offset] = value
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                image.disk_payload(changed)
        self.assertEqual(image.disk_payload(ECALL)[0], "ecall")


if __name__ == "__main__":
    unittest.main()
