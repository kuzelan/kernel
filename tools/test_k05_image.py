"""Focused tests of K0.5 image binding. The full proof uses the real link."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import struct
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k05_image as image


def synthetic_elf():
    # Minimal synthetic headers for this check only. No acceptance claim.
    data = bytearray(8552)
    struct.pack_into("<16sHHIQQQIHHHHHH", data, 0, b"\x7fELF\x02\x01\x01",
                     2, 243, 1, 0x80000000, 64, 8232, 0, 64, 56, 2, 64, 5, 4)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 4096, 0x80000000, 0x80000000, 8, 8, 4096)
    struct.pack_into("<IIQQQQQQ", data, 120, 1, 5, 8192, 0x80001000, 0x80001000, 4, 4096, 4096)
    for i, kind in enumerate([0, 1, 1, 8, 3]):
        data[8236 + 64*i] = kind
    return data


def image_log(data):
    # Model the tool outputs from raw bytes and the two specified ranges.
    b, u = 0x80000000, 0x80001000
    records = [[5, 4096, b, 8, 8, 4096], [5, 8192, u, 4, 4096, 4096]]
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
    fixture = (image.ROOT / "proof/k05/Image.lean").read_bytes()
    source = image.k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    lines = [
        "command entry-assemble zig -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
        "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o entry.o entry.s",
        "stage entry-assemble 0 0.010000", f"artifact entry.o 632 {image.OBJECT}",
        "command entry-link zig ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
        "--fatal-warnings --strip-all -T ../../proof/k05/entry.ld -o entry.elf entry.o",
        "stage entry-link 0 0.010000", f"artifact entry.elf 8552 {image.sha(data)}",
        disk.getvalue().rstrip(), "binding " + json.dumps(binding),
        f"artifact Checked.lean {len(source)} {image.sha(source)}",
        "command check lean -j1 -t0 -DwarningAsError=true Checked.lean",
    ]
    for module in ("K04", "K05"):
        for line in (image.ROOT / "proof" / module.lower() / "Image.lean").read_text().splitlines():
            if line.startswith("#print axioms "):
                name = line.split()[-1]
                closed = name in {"source_bound", "lookup_congr", "bounds"}
                report = "does not depend on any axioms" if closed else "depends on axioms: [propext, Quot.sound]"
                lines.append(f"'{module}.{name}' {report}")
    lines.extend(["transcription " + json.dumps(list(data)), "probe " + probe, "stage check 0 0.010000",
                  "rocq " + linked.hex(), f"artifact Linked.v {len(linked)} {image.sha(linked)}", ""])
    return "\n".join(lines)


class Binding(unittest.TestCase):
    def test_image_transcript(self):
        data = synthetic_elf()
        data[4096:4104] = bytes.fromhex("73 00 20 30 13 00 00 00")
        data[8192:8196] = bytes.fromhex("93 02 a0 02")
        log = image_log(data)
        altered = data.copy()
        altered[2048] = 1  # padding, outside both load segments
        changes = [
            (data.hex(), altered.hex(), "disk identity"),
            (json.dumps(list(data)), json.dumps(list(altered)), "expected transcription"),
            (", 0x0, ", ", 0x1, ", "binding word"),
            ("'K05.linked_exact' depends on axioms: [propext", "'K05.linked_exact' depends on axioms: [Classical.choice",
             "expected 'K05.linked_exact'"),
            ("'K05.bounds' does not depend on any axioms", "'K05.bounds' depends on axioms: [propext]",
             "expected 'K05.bounds'"),
            ("[2147483652,19,5,4100]", "[2147483652,19,6,4100]", "image lookup"),
            ("[2147483656]", "[2147483657]", "image lookup"),
            ("[2147487748,0,5,null]", "[2147487748,0,5,8196]", "image lookup"),
            ("[2147491840]", "[2147491840,0,5,null]", "image lookup"),
            (b"0x13.".hex(), b"0x14.".hex(), "linked4 at 0x80000004"),
            (b"0x93.".hex(), b"0x13.".hex(), "linked8 at 0x80001000"),
        ]
        with patch.object(image, "ELF", image.sha(data)):
            good = image.audit_log(log, "lean", "zig")
            self.assertEqual(good["Linked.v"], image.sha(image.linked_from_log(log)))
            for old, new, reason in changes:
                with self.subTest(reason=reason):
                    self.assertIn(old, log)
                    with self.assertRaisesRegex(ValueError, reason):
                        image.audit_log(log.replace(old, new, 1), "lean", "zig")
            self.assertEqual(image.audit_log(log, "lean", "zig"), good)

    def test_whole_file_including_padding_and_partial_final_word(self):
        data = bytes(128) + b"\xab"
        binding = "def linked : File := unpack 129 [0x0, 0xab]\n"
        image.check_binding(data, binding)
        with self.assertRaisesRegex(ValueError, "binding word 0"):
            image.check_binding(data, binding.replace("0x0", "0x1"))
        with self.assertRaisesRegex(ValueError, "binding word 1"):
            image.check_binding(data, binding.replace("0xab", "0x1ab"))
        with self.assertRaisesRegex(ValueError, "binding length"):
            image.check_binding(data, binding.replace(", 0xab", ""))

    def test_relocation_or_changed_physical_address(self):
        data = synthetic_elf()
        self.assertEqual(image.disk_payload(data), bytes(12))
        moved = data.copy()
        moved[145] = 0x20
        with self.assertRaisesRegex(ValueError, "load header at 120"):
            image.disk_payload(moved)
        data[8236 + 64*3] = 4  # SHT_RELA
        with self.assertRaisesRegex(ValueError, "unexpected section type"):
            image.disk_payload(data)

    def test_rocq_uses_extracted_bytes_and_requires_agreement(self):
        probe = image.expected_probe()
        payload = bytes.fromhex("73 00 20 30 13 00 00 00 93 02 a0 02")
        original = image.rocq_input(json.dumps(probe))
        image.check_rocq(original, probe, payload)
        probe[2][4097][1] = 0x13  # first user byte
        changed = image.rocq_input(json.dumps(probe))
        self.assertNotEqual(original, changed)
        for source in (original, changed):
            with self.assertRaisesRegex(ValueError, "linked8 at 0x80001000"):
                image.check_rocq(source, probe, payload)

    def test_pad_and_fill_remain_distinct(self):
        probe = image.expected_probe()
        self.assertEqual(probe[2][8], [0x80000007, 0, 5, 4103])
        self.assertEqual(probe[2][9], [0x80000008])
        self.assertEqual(probe[2][-2], [0x80001fff, 0, 5, None])
        self.assertEqual(probe[2][-1], [0x80002000])
        payload = bytes.fromhex("73 00 20 30 13 00 00 00 93 02 a0 02")
        for index, source in ((8, None), (-2, 8196)):
            old = probe[2][index][3]
            probe[2][index][3] = source
            with self.assertRaisesRegex(ValueError, "Rocq module"):
                image.check_rocq(image.rocq_input(json.dumps(probe)), probe, payload)
            probe[2][index][3] = old


if __name__ == "__main__":
    unittest.main()
