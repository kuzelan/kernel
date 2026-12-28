"""Focused tests of K0.7 image binding. The full proof uses the real links."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import re
import struct
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k07_image as image

BASES = {"linked": 0x80000000, "high": 0x87dfe000}
WORD = {"advance": "13 05 45 00", "repeat": "13 05 05 00"}
USER = "93 02 a0 02 73 00 00 00 97 05 00 00"


def machine(word):
    return f"73 00 20 30 73 25 10 34 {word} 73 10 15 34 13 05 30 12 73 00 20 30"


def synthetic_elf(base, machine, user):
    # Minimal synthetic headers for this check only. No acceptance claim.
    data, machine, user = bytearray(8560), bytes.fromhex(machine), bytes.fromhex(user)
    struct.pack_into("<16sHHIQQQIHHHHHH", data, 0, b"\x7fELF\x02\x01\x01",
                     2, 243, 1, base, 64, 8240, 0, 64, 56, 2, 64, 5, 4)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 4096, base, base, len(machine), len(machine), 4096)
    struct.pack_into("<IIQQQQQQ", data, 120, 1, 5, 8192, base + 4096, base + 4096, len(user), 4096, 4096)
    for i, kind in enumerate([0, 1, 1, 8, 3]):
        data[8244 + 64*i] = kind
    data[4096:4096+len(machine)] = machine
    data[8192:8192+len(user)] = user
    return data


def files(case):
    return {name: synthetic_elf(base, machine(WORD[case]), USER) for name, base in BASES.items()}


def image_log(data, case, pair=image.TRIP):
    code, page = len(pair.machine[case]), len(pair.user)
    # Model the tool outputs from raw bytes and the specified ranges.
    probes = {}
    for name, b in BASES.items():
        records = [[5, 4096, b, code, code, 4096], [5, 8192, b + 4096, page, 4096, 4096]]
        cells = []
        for address in range(b - 1, b + 8193):
            cell = [address]
            for flags, offset, base, length, size, _ in records:
                d = address - base
                if 0 <= d < size:
                    cell += [data[name][offset + d], flags, offset + d] if d < length else [0, flags, None]
            cells.append(cell)
        probes[name] = json.dumps([b, records, cells], separators=(",", ":"))
    linked = image.rocq_input(probes, pair)
    with redirect_stdout(StringIO()) as disk:
        binding = "".join(image.k04.bind(name, data[name]) for name in BASES)
    proof = image.ROOT / "proof"
    fixture = b"\n".join((proof / name).read_bytes() for name in pair.fixtures)
    source = image.k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    lines = [
        f"command {pair.name}-assemble zig -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
        "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj "
        f"-o {pair.name}.o {pair.name}.s", f"stage {pair.name}-assemble 0 0.010000",
        f"artifact {pair.name}.o {pair.object_length} {pair.objects[case]}"]
    for name, (file, _, _) in pair.links.items():
        lines += [f"command {file}-link zig ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
                  f"--fatal-warnings --strip-all -T ../../proof/{pair.step}/{file}.ld -o {file}.elf {pair.name}.o",
                  f"stage {file}-link 0 0.010000", f"artifact {file}.elf 8560 {image.sha(data[name])}"]
    lines += [disk.getvalue().rstrip(), "binding " + json.dumps(binding),
              f"artifact Checked.lean {len(source)} {image.sha(source)}",
              "command check lean -j1 -t0 -DwarningAsError=true Checked.lean"]
    for path in ("k04/Image.lean", *pair.fixtures):
        text = (proof / path).read_text()
        module = re.search(r"^namespace (\w+)$", text, re.M)[1]
        for line in text.splitlines():
            if line.startswith("#print axioms "):
                name = line.split()[-1]
                report = {"source_bound": "does not depend on any axioms", "lookup_congr": "does not depend on any axioms",
                          "bases": "depends on axioms: [propext]"}.get(name, "depends on axioms: [propext, Quot.sound]")
                lines.append(f"'{module}.{name}' {report}")
    lines += [f"transcription {name} " + json.dumps(list(data[name])) for name in BASES]
    lines += [f"probe {name} {probe}" for name, probe in probes.items()]
    lines += ["stage check 0 0.010000", "rocq " + linked.hex(), f"artifact {pair.module}.v {len(linked)} {image.sha(linked)}", ""]
    return "\n".join(lines)


def line(log, prefix):
    return next(x for x in log.split("\n") if x.startswith(prefix))


class Binding(unittest.TestCase):
    def setUp(self):
        self.data = {case: files(case) for case in WORD}
        pins = patch.dict(image.ELF, {name: {case: image.sha(self.data[case][name]) for case in WORD}
                                           for name in BASES})
        pins.start()
        self.addCleanup(pins.stop)
        self.logs = {case: image_log(self.data[case], case) for case in WORD}

    def rejected(self, log, old, new, reason):
        with self.subTest(reason=reason, new=new[:60]):
            self.assertIn(old, log)
            with self.assertRaisesRegex(ValueError, reason):
                image.audit_log(log.replace(old, new, 1), "lean", "zig")

    def test_each_case_accepted_and_classified(self):
        for case, log in self.logs.items():
            good = image.audit_log(log, "lean", "zig")
            self.assertEqual((good["case"], good["Files.v"]), (case, image.sha(image.linked_from_log(log))))

    def test_third_instruction_and_mixed_files(self):
        log, other = self.logs["advance"], self.logs["repeat"]
        third = synthetic_elf(BASES["high"], machine("13 05 85 00"), USER)  # an advance of eight
        self.rejected(log, line(log, "disk high "), "disk high " + third.hex(), "payload")
        for prefix, reason in (
            ("disk linked ", "disk identity of linked"), ("artifact trip.o ", "object identity"),
            ("artifact high.elf ", "disk identity of high"), ("binding ", "binding word"),
            ("transcription high ", "expected transcription high"), ("probe linked ", "image lookup of linked"),
            ("rocq ", "Rocq module"),
        ):
            self.rejected(log, line(log, prefix), line(other, prefix), reason)
        # The files may not select different cases, even if each is valid alone.
        mixed = log
        for prefix in ("artifact high.elf ", "disk high "):
            mixed = mixed.replace(line(log, prefix), line(other, prefix), 1)
        with self.assertRaisesRegex(ValueError, "the two files hold different handlers"):
            image.audit_log(mixed, "lean", "zig")
        # Nor may the two bases be exchanged.
        self.rejected(log, line(log, "disk linked "), line(log, "disk high ").replace("high", "linked"), "ELF header")
        image.audit_log(log, "lean", "zig")

    def test_changed_observations(self):
        log = self.logs["advance"]
        report = "'K07.linked_exact' depends on axioms: [propext, Quot.sound]"
        for old, new, reason in (
            ("[2147483656,19,5,4104]", "[2147483656,19,6,4104]", "image lookup of linked"),
            ("[2147483658,69,5,4106]", "[2147483658,5,5,4106]", "image lookup of linked"),
            ("[2147487756,0,5,null]", "[2147487756,0,5,8204]", "image lookup of linked"),
            ("[2147483672]", "[2147483672,0,5,null]", "image lookup of linked"),
            ("[2279596055,48,5,4119]", "[2279596055,48,5,4120]", "image lookup of high"),
            ("[2279604224]", "[2279604224,0,5,null]", "image lookup of high"),
            (report, report[:-1] + ", Classical.choice]", "expected 'K07.linked_exact'"),
            (report + "\n", "", "expected 'K07.linked_exact'"),
        ):
            self.rejected(log, old, new, reason)
        image.audit_log(log, "lean", "zig")

    def test_relocation_or_changed_header(self):
        data = self.data["advance"]["high"]
        self.assertEqual(image.disk_case(data, BASES["high"]), "advance")
        for offset, value, reason in (
            (145, 0x20, "load header at 120"),  # second p_paddr
            (8244 + 64*3, 4, "unexpected section type"),  # SHT_RELA
            (4100, 0x13, "payload"), (8200, 0x17, "payload"),
        ):
            changed = data.copy()
            changed[offset] = value
            with self.subTest(offset=offset), self.assertRaisesRegex(ValueError, reason):
                image.disk_case(changed, BASES["high"])


if __name__ == "__main__":
    unittest.main()
