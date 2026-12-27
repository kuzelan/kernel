"""K0.7 trial images and transcript audit. Run LEAN ZIG in a fresh trial copy."""

import argparse
import contextlib
import io
import json
from pathlib import Path
import platform
import re
import resource
import struct
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k04
import k05_image as k05
from k05_image import check_binding, linked_from_log, require, sha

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


def rocq_input(probes):
    # Serialize only each entry and the file-backed cells, in the extractor's order.
    text = "From Stdlib Require Import ZArith List Lia.\nImport ListNotations.\nLocal Open Scope Z_scope.\n"
    for name, (_, _, prefix) in LINKS.items():
        entry, _, cells = json.loads(probes[name])
        values = [c[1] for c in cells if len(c) == 4 and c[3] is not None]
        require(len(values) == 36, "file-backed bytes")
        text += f"Definition {prefix}_entry := {entry:#x}.\n"
        for part, data in (("machine", values[:24]), ("user", values[24:])):
            text += f"Definition {prefix}_{part} := [{'; '.join(f'{v:#04x}' for v in data)}].\n"
    return text.encode()


def build(lean, zig, deadline):
    k04.OUT.mkdir()
    k04.link(zig, "trip", "k07", deadline)
    k04.stage("high-link", [
        zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none",
        "--fatal-warnings", "--strip-all", "-T", "../../proof/k07/high.ld",
        "-o", "high.elf", "trip.o"], deadline)
    k04.artifact("high.elf")
    data = {name: (k04.OUT / f"{file}.elf").read_bytes() for name, (file, _, _) in LINKS.items()}
    binding = "".join(k04.bind(name, data[name]) for name in LINKS)
    print("binding", json.dumps(binding))
    fixture = Path("proof/k07/Image.lean").read_bytes()
    require(fixture.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    source = k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage("check", [lean, *k04.OPTIONS, "Checked.lean"], deadline)
    run.check_returncode()
    for name, (file, _, _) in LINKS.items():
        require((k04.OUT / f"{file}.elf").read_bytes() == data[name], "linked file changed")
    lines = run.stdout.splitlines()[-2:]
    with FILES.open("xb") as output:
        output.write(rocq_input({name: line.removeprefix(f"probe {name} ")
                                 for name, line in zip(LINKS, lines, strict=True)}))
    linked = FILES.read_bytes()
    print("rocq", linked.hex())
    print("artifact Files.v", len(linked), sha(linked))


# Independently check the transcript, including the bytes read back from disk.
# Only these static fixtures are in scope. Section data is outside K0.4.
def disk_case(data, base):
    """Return the case one linked file selects."""
    require(len(data) == ELF_LENGTH, "ELF length")
    require(struct.unpack_from("<16sHHIQQQIHHHHHH", data) == (
        b"\x7fELF\x02\x01\x01" + bytes(9), 2, 243, 1, base, 64, 8240, 0, 64, 56, 2, 64, 5, 4),
        "ELF header")
    for pos, expected in (
        (64, (1, 5, 4096, base, base, 24, 24, 4096)),
        (120, (1, 5, 8192, base+4096, base+4096, 12, 4096, 4096)),
    ):
        require(struct.unpack_from("<IIQQQQQQ", data, pos) == expected, f"load header at {pos}")
    # NULL, PROGBITS, PROGBITS, NOBITS, STRTAB. No relocation or dynamic sections.
    kinds = [struct.unpack_from("<I", data, 8240 + 64*i + 4)[0] for i in range(5)]
    require(kinds == [0, 1, 1, 8, 3], "unexpected section type")
    cases = [case for case, word in WORDS.items() if data[4104:4108] == word]
    require(len(cases) == 1, "third instruction at T+4")
    require(data[4096:4120] == MACHINE[cases[0]] and data[8192:8204] == USER, "payload")
    return cases[0]


def expected_probe(case, base):
    # Independent fixed predictions, never fed to the proof or Rocq generator.
    user = base + 4096
    cells = [[base-1]]
    cells.extend([base+i, v, 5, 4096+i] for i, v in enumerate(MACHINE[case]))
    cells.extend([a] for a in range(base+24, user))
    cells.extend([user+i, v, 5, 8192+i] for i, v in enumerate(USER))
    cells.extend([a, 0, 5, None] for a in range(user+12, user+4096))
    cells.append([user+4096])
    return [base, [[5, 4096, base, 24, 24, 4096], [5, 8192, user, 12, 4096, 4096]], cells]


def expected_rocq(case):
    # The same predictions as text, so the generated module is compared whole.
    lines = ["From Stdlib Require Import ZArith List Lia.", "Import ListNotations.", "Local Open Scope Z_scope."]
    for _, base, prefix in LINKS.values():
        lines.append(f"Definition {prefix}_entry := 0x{base:x}.")
        for part, data in (("machine", MACHINE[case]), ("user", USER)):
            lines.append(f"Definition {prefix}_{part} := [" + "; ".join("0x" + data[i:i+1].hex()
                                                                      for i in range(len(data))) + "].")
    return "\n".join(lines).encode() + b"\n"


def audit_log(log, lean, zig):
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

    expect(f"command trip-assemble {zig} -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
           "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o trip.o trip.s")
    stage("trip-assemble")
    object_report, elf_reports = take("artifact trip.o "), {}
    for name, (file, _, _) in LINKS.items():
        expect(f"command {file}-link {zig} ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
               f"--fatal-warnings --strip-all -T ../../proof/k07/{file}.ld -o {file}.elf trip.o")
        stage(f"{file}-link")
        elf_reports[name] = take(f"artifact {file}.elf ")
    cases, disk = set(), {}
    for name, (_, base, _) in LINKS.items():
        text = take(f"disk {name} ")
        disk[name] = data = bytes.fromhex(text)
        case = disk_case(data, base)
        cases.add(case)
        require(text == data.hex() and sha(data) == ELF[name][case]
                and elf_reports[name] == f"{ELF_LENGTH} {ELF[name][case]}", f"disk identity of {name}")
    require(len(cases) == 1, "the two files hold different handlers")
    case = cases.pop()
    require(object_report == f"{OBJECT_LENGTH} {OBJECT[case]}", "object identity")
    raw = take("binding ")
    binding = json.loads(raw)
    require(isinstance(binding, str) and json.dumps(binding) == raw, "binding syntax")
    parts = binding.splitlines(keepends=True)
    require(len(parts) == len(LINKS), "one definition for each file")
    for name, part in zip(LINKS, parts):
        require(part.startswith(f"def {name} : "), "definition order")
        check_binding(disk[name], part.replace(f"def {name} : ", "def linked : ", 1))
    src = ROOT / "proof"
    source = b"\n".join((src / name).read_bytes() for name in
                        ("k04/Image.lean", "k04/Main.lean", "k07/Image.lean"))
    source = source.replace(b"-- INPUTS\n", binding.encode())
    expect(f"artifact Checked.lean {len(source)} {sha(source)}")
    expect(f"command check {lean} -j1 -t0 -DwarningAsError=true Checked.lean")
    for name in [f"K04.{n}" for n in k05.K04] + ["K07.bases", "K07.lookup_layout", "K07.linked_exact"]:
        if name in {"K04.source_bound", "K04.lookup_congr"}:
            expect(f"'{name}' does not depend on any axioms")
        else:
            axioms = "propext" if name == "K07.bases" else "propext, Quot.sound"
            expect(f"'{name}' depends on axioms: [{axioms}]")
    for name in LINKS:
        expect(f"transcription {name} " + json.dumps(list(disk[name])))
    for name, (_, base, _) in LINKS.items():
        require(take(f"probe {name} ") == json.dumps(expected_probe(case, base), separators=(",", ":")),
                f"image lookup of {name}")
    stage("check")
    linked = linked_from_log(log)
    expect("rocq " + linked.hex())
    require(linked == expected_rocq(case), "Rocq module")
    expect(f"artifact Files.v {len(linked)} {sha(linked)}")
    require(list(lines) == [""], "unexpected trailing output")
    return {"case": case, "trip.o": OBJECT[case], "trip.elf": ELF["linked"][case], "high.elf": ELF["high"][case],
            "Checked.lean": sha(source), "Files.v": sha(linked)}


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("zig", type=Path)
    args = parser.parse_args()
    require(Path.cwd() == ROOT and not Path(".git").exists() and FILES.parent.is_dir()
            and not k04.OUT.exists() and not FILES.exists(), "expected fresh K0.7 trial")
    require((platform.system(), platform.machine(), sys.version_info[:3]) ==
            ("Darwin", "arm64", (3, 15, 2)), "expected ARM64 macOS and Python 3.15.2")
    k04.pin(Path(sys.executable), k05.PYTHON)
    k04.pin(args.lean, k04.LEAN)
    k04.pin(args.zig, k04.ZIG)
    for name, pin in k05.PINS.items():
        k04.pin(ROOT / name, pin)
    log = io.StringIO()
    try:
        with contextlib.redirect_stdout(log):
            build(args.lean, args.zig, start + 1800)
        audit_log(log.getvalue(), args.lean, args.zig)
    finally:
        print(log.getvalue(), end="")
    for target in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN):
        require(0 < resource.getrusage(target).ru_maxrss <= 8 * 2**30, "image RSS")
    require(time.monotonic() - start <= 1800, "image timeout")


if __name__ == "__main__":
    main()
