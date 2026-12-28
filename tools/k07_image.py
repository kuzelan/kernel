"""K0.7 trial images and transcript audit. Run LEAN ZIG in a fresh trial copy. Later steps pass their own Pair."""

from dataclasses import dataclass
import json
from pathlib import Path
import re
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k04
import k05_image as k05
from k05_image import check_binding, linked_from_log, require, sha
import k06_image

FILES = Path("build/k07/Files.v")
# One object, linked twice. Each file name with its base and its Rocq prefix.
LINKS = {"linked": ("trip", 0x80000000, "first"), "high": ("high", 0x87dfe000, "second")}
# The two admitted instructions at T+4, with separate fixed predictions.
WORDS = {"advance": bytes.fromhex("13054500"), "repeat": bytes.fromhex("13050500")}
MACHINE = {case: bytes.fromhex("73002030 73251034") + word + bytes.fromhex("73101534 13053012 73002030")
           for case, word in WORDS.items()}
USER = bytes.fromhex("9302a002 73000000 97050000")
OBJECT_LENGTH, ELF_LENGTH = 656, 8560
OBJECT = {"advance": "8fc2cfd59416210a2d1a32b5cd1560df6c30cc6f09257ce82d06bcaccb6f73ca",
          "repeat": "ae4dac38478f024c4576efc77de194f5ed1e087cf9ea839ef985d30dc9a449c1"}
ELF = {"linked": {"advance": "577fbc508fbbe207b836fd5adff0f727375ae8bac0372b84b046c52c06a785fb",
                  "repeat": "47b60561edb3c8410ed27c59d5d31d59c66d8c4f8bd9a6536de5dcf02fa34735"},
       "high": {"advance": "e68a0635a27e217e4178e25c1c347b6ba20cd02a156d35e20b8c41a3e0f45687",
                "repeat": "7cccc1753532bac9ca61f9d18b9d03f9e1e127d988b574c46a44655c622ae55c"}}


@dataclass(frozen=True)
class Pair:
    """One object linked at two bases, its admitted Machine code and the predicted files of each case."""
    step: str
    name: str
    links: dict
    machine: dict
    user: bytes
    object_length: int
    elf_length: int
    objects: dict
    elves: dict
    module: str = "Files"
    # The Lean files checked after K0.4's, and the theorems they report in order.
    fixtures: tuple = ("k07/Image.lean",)
    reports: tuple = ("K07.bases", "K07.lookup_layout", "K07.linked_exact")


TRIP = Pair("k07", "trip", LINKS, MACHINE, USER, OBJECT_LENGTH, ELF_LENGTH, OBJECT, ELF)


def rocq_input(probes, pair=TRIP):
    # Serialize only each entry and the file-backed cells, in the extractor's order.
    text = "From Stdlib Require Import ZArith List Lia.\nImport ListNotations.\nLocal Open Scope Z_scope.\n"
    for name, (_, _, prefix) in pair.links.items():
        entry, records, cells = json.loads(probes[name])
        values, split = [c[1] for c in cells if len(c) == 4 and c[3] is not None], records[0][3]
        require(len(values) == split + records[1][3], "file-backed bytes")
        text += f"Definition {prefix}_entry := {entry:#x}.\n"
        for part, data in (("machine", values[:split]), ("user", values[split:])):
            text += f"Definition {prefix}_{part} := [{'; '.join(f'{v:#04x}' for v in data)}].\n"
    return text.encode()


def build(lean, zig, deadline, pair=TRIP):
    output = Path("build", pair.step, pair.module + ".v")
    k04.OUT.mkdir()
    k04.link(zig, pair.name, pair.step, deadline)
    k04.stage("high-link", [
        zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none",
        "--fatal-warnings", "--strip-all", "-T", f"../../proof/{pair.step}/high.ld",
        "-o", "high.elf", f"{pair.name}.o"], deadline)
    k04.artifact("high.elf")
    data = {name: (k04.OUT / f"{file}.elf").read_bytes() for name, (file, _, _) in pair.links.items()}
    binding = "".join(k04.bind(name, data[name]) for name in pair.links)
    print("binding", json.dumps(binding))
    fixture = b"\n".join(Path("proof", name).read_bytes() for name in pair.fixtures)
    require(fixture.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    source = k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage("check", [lean, *k04.OPTIONS, "Checked.lean"], deadline)
    run.check_returncode()
    for name, (file, _, _) in pair.links.items():
        require((k04.OUT / f"{file}.elf").read_bytes() == data[name], "linked file changed")
    lines = run.stdout.splitlines()[-2:]
    with output.open("xb") as target:
        target.write(rocq_input({name: line.removeprefix(f"probe {name} ")
                                 for name, line in zip(pair.links, lines, strict=True)}, pair))
    linked = output.read_bytes()
    print("rocq", linked.hex())
    print(f"artifact {pair.module}.v", len(linked), sha(linked))


# Independently check the transcript, including the bytes read back from disk.
# Only these static fixtures are in scope. Section data is outside K0.4.
def disk_case(data, base, pair=TRIP):
    """Return the case one linked file selects."""
    require(len(data) == pair.elf_length, "ELF length")
    size, sections = len(next(iter(pair.machine.values()))), pair.elf_length - 5*64
    require(struct.unpack_from("<16sHHIQQQIHHHHHH", data) == (
        b"\x7fELF\x02\x01\x01" + bytes(9), 2, 243, 1, base, 64, sections, 0, 64, 56, 2, 64, 5, 4),
        "ELF header")
    for pos, expected in (
        (64, (1, 5, 4096, base, base, size, size, 4096)),
        (120, (1, 5, 8192, base+4096, base+4096, len(pair.user), 4096, 4096)),
    ):
        require(struct.unpack_from("<IIQQQQQQ", data, pos) == expected, f"load header at {pos}")
    # NULL, PROGBITS, PROGBITS, NOBITS, STRTAB. No relocation or dynamic sections.
    kinds = [struct.unpack_from("<I", data, sections + 64*i + 4)[0] for i in range(5)]
    require(kinds == [0, 1, 1, 8, 3], "unexpected section type")
    cases = [case for case, program in pair.machine.items() if data[4096:4096+size] == program]
    require(len(cases) == 1 and data[8192:8192+len(pair.user)] == pair.user, "payload")
    return cases[0]


def expected_probe(case, base, pair=TRIP):
    # Independent fixed predictions. A trial never feeds them to the files it checks. Later steps rebuild the
    # accepted constants of an earlier step from them, under a pinned digest.
    user, size, page = base + 4096, len(pair.machine[case]), len(pair.user)
    cells = [[base-1]]
    cells.extend([base+i, v, 5, 4096+i] for i, v in enumerate(pair.machine[case]))
    cells.extend([a] for a in range(base+size, user))
    cells.extend([user+i, v, 5, 8192+i] for i, v in enumerate(pair.user))
    cells.extend([a, 0, 5, None] for a in range(user+page, user+4096))
    cells.append([user+4096])
    return [base, [[5, 4096, base, size, size, 4096], [5, 8192, user, page, 4096, 4096]], cells]


def expected_rocq(case, pair=TRIP):
    # The same predictions as text, so the generated module is compared whole.
    lines = ["From Stdlib Require Import ZArith List Lia.", "Import ListNotations.", "Local Open Scope Z_scope."]
    for _, base, prefix in pair.links.values():
        lines.append(f"Definition {prefix}_entry := 0x{base:x}.")
        for part, data in (("machine", pair.machine[case]), ("user", pair.user)):
            lines.append(f"Definition {prefix}_{part} := [" + "; ".join("0x" + data[i:i+1].hex()
                                                                      for i in range(len(data))) + "].")
    return "\n".join(lines).encode() + b"\n"


def audit_log(log, lean, zig, pair=TRIP):
    lines = iter(log.split("\n"))

    def take(prefix):
        line = next(lines, None)
        require(line is not None and line.startswith(prefix), f"expected {prefix[:80]}")
        return line[len(prefix):]

    def expect(line):
        require(not take(line), f"extra output after {line[:80]}")

    def stage(name):
        seconds = take(f"stage {name} 0 ")
        require(re.fullmatch(r"\d+\.\d{6}", seconds) and 0 < float(seconds) <= 1800,
                f"time for {name}")

    expect(f"command {pair.name}-assemble {zig} -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
           "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj "
           f"-o {pair.name}.o {pair.name}.s")
    stage(f"{pair.name}-assemble")
    object_report, elf_reports = take(f"artifact {pair.name}.o "), {}
    for name, (file, _, _) in pair.links.items():
        expect(f"command {file}-link {zig} ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
               f"--fatal-warnings --strip-all -T ../../proof/{pair.step}/{file}.ld -o {file}.elf {pair.name}.o")
        stage(f"{file}-link")
        elf_reports[name] = take(f"artifact {file}.elf ")
    cases, disk = set(), {}
    for name, (_, base, _) in pair.links.items():
        text = take(f"disk {name} ")
        disk[name] = data = bytes.fromhex(text)
        case = disk_case(data, base, pair)
        cases.add(case)
        require(text == data.hex() and sha(data) == pair.elves[name][case]
                and elf_reports[name] == f"{pair.elf_length} {pair.elves[name][case]}", f"disk identity of {name}")
    require(len(cases) == 1, "the two files hold different handlers")
    case = cases.pop()
    require(object_report == f"{pair.object_length} {pair.objects[case]}", "object identity")
    raw = take("binding ")
    binding = json.loads(raw)
    require(isinstance(binding, str) and json.dumps(binding) == raw, "binding syntax")
    parts = binding.splitlines(keepends=True)
    require(len(parts) == len(pair.links), "one definition for each file")
    for name, part in zip(pair.links, parts):
        require(part.startswith(f"def {name} : "), "definition order")
        check_binding(disk[name], part.replace(f"def {name} : ", "def linked : ", 1))
    src = ROOT / "proof"
    source = b"\n".join((src / name).read_bytes() for name in ("k04/Image.lean", "k04/Main.lean", *pair.fixtures))
    source = source.replace(b"-- INPUTS\n", binding.encode())
    expect(f"artifact Checked.lean {len(source)} {sha(source)}")
    expect(f"command check {lean} -j1 -t0 -DwarningAsError=true Checked.lean")
    for name in (*(f"K04.{n}" for n in k05.K04), *pair.reports):
        if name in {"K04.source_bound", "K04.lookup_congr"}:
            expect(f"'{name}' does not depend on any axioms")
        else:
            axioms = "propext" if name == pair.reports[0] else "propext, Quot.sound"
            expect(f"'{name}' depends on axioms: [{axioms}]")
    for name in pair.links:
        expect(f"transcription {name} " + json.dumps(list(disk[name])))
    for name, (_, base, _) in pair.links.items():
        require(take(f"probe {name} ") == json.dumps(expected_probe(case, base, pair), separators=(",", ":")),
                f"image lookup of {name}")
    stage("check")
    linked = linked_from_log(log)
    expect("rocq " + linked.hex())
    require(linked == expected_rocq(case, pair), "Rocq module")
    expect(f"artifact {pair.module}.v {len(linked)} {sha(linked)}")
    require(list(lines) == [""], "unexpected trailing output")
    return {"case": case, f"{pair.name}.o": pair.objects[case],
            **{f"{file}.elf": pair.elves[name][case] for name, (file, _, _) in pair.links.items()},
            "Checked.lean": sha(source), f"{pair.module}.v": sha(linked)}


if __name__ == "__main__":
    k06_image.main("K0.7", FILES, build, audit_log)
