"""K0.6 trial image and transcript audit. Run LEAN ZIG in a fresh trial copy."""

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
from k05_image import B, U, check_binding, linked_from_log, require, sha

LINKED = Path("build/k06/Bytes.v")
# The two admitted instructions at U+4, with separate fixed predictions.
WORDS = {"ecall": bytes.fromhex("73000000"), "illegal": bytes.fromhex("731000c0")}
MACHINE = bytes.fromhex("73 00 20 30 73 90 02 34")
ADDI = bytes.fromhex("93 02 a0 02")
OBJECT_LENGTH, ELF_LENGTH = 632, 8552
OBJECT = {"ecall": "3f59ca1ed1829504fc95682e0533bf83b3df51ccca28a40665f6ca6c803373ee",
          "illegal": "ff9bea073c2dc7eb1192a19bbcd2b55f042269589df9be7377614de253d42e26"}
ELF = {"ecall": "a4ca7c7619d1d4571deb78efc4e067d3b127b9fe023ab189c02c18c69ec2b6e2",
       "illegal": "6715453d8f0ebf02a4785a89c4cd50787bd75ce97ff68157cdfb04b55ea957d0"}


def rocq_input(probe):
    # Serialize only the file-backed cells, in the extractor's address order.
    _, _, cells = json.loads(probe)
    values = [c[1] for c in cells if len(c) == 4 and c[3] is not None]
    text = ("From Stdlib Require Import ZArith.\n"
            "From stdpp Require Import bitvector.definitions.\n"
            "Local Open Scope Z_scope.\n")
    for i, v in enumerate(values):
        text += f"Definition byte{i} : bv 8 := Z_to_bv 8 0x{v:02x}.\n"
    return text.encode()


def build(lean, zig, deadline):
    k04.OUT.mkdir()
    data = k04.link(zig, "trap", "k06", deadline)
    binding = k04.bind("linked", data)
    print("binding", json.dumps(binding))
    fixture = Path("proof/k06/Image.lean").read_bytes()
    require(fixture.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    source = k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage("check", [lean, *k04.OPTIONS, "Checked.lean"], deadline)
    run.check_returncode()
    require((k04.OUT / "trap.elf").read_bytes() == data, "linked file changed")
    with LINKED.open("xb") as output:
        output.write(rocq_input(run.stdout.splitlines()[-1].removeprefix("probe ")))
    linked = LINKED.read_bytes()
    print("rocq", linked.hex())
    print("artifact Bytes.v", len(linked), sha(linked))


# Independently check the transcript, including the bytes read back from disk.
# Only these two static fixtures are in scope. Section data is outside K0.4.
def disk_payload(data):
    """Return the case the file selects and its file-backed bytes."""
    require(len(data) == ELF_LENGTH, "ELF length")
    require(struct.unpack_from("<16sHHIQQQIHHHHHH", data) == (
        b"\x7fELF\x02\x01\x01" + bytes(9), 2, 243, 1, B, 64, 8232, 0, 64, 56, 2, 64, 5, 4),
        "ELF header")
    for pos, expected in (
        (64, (1, 5, 4096, B, B, 8, 8, 4096)),
        (120, (1, 5, 8192, U, U, 8, 4096, 4096)),
    ):
        require(struct.unpack_from("<IIQQQQQQ", data, pos) == expected, f"load header at {pos}")
    # NULL, PROGBITS, PROGBITS, NOBITS, STRTAB. No relocation or dynamic sections.
    kinds = [struct.unpack_from("<I", data, 8232 + 64*i + 4)[0] for i in range(5)]
    require(kinds == [0, 1, 1, 8, 3], "unexpected section type")
    cases = [case for case, word in WORDS.items() if data[8196:8200] == word]
    require(len(cases) == 1, "third instruction at U+4")
    payload = data[4096:4104] + data[8192:8200]
    require(payload == MACHINE + ADDI + WORDS[cases[0]], "payload")
    return cases[0], payload


def expected_probe(case):
    # Independent fixed predictions, never fed to the proof or Rocq generator.
    cells = [[B-1]]
    cells.extend([B+i, v, 5, 4096+i] for i, v in enumerate(MACHINE))
    cells.extend([a] for a in range(B+8, U))
    cells.extend([U+i, v, 5, 8192+i] for i, v in enumerate(ADDI + WORDS[case]))
    cells.extend([a, 0, 5, None] for a in range(U+8, U+4096))
    cells.append([U+4096])
    return [B, [[5, 4096, B, 8, 8, 4096], [5, 8192, U, 8, 4096, 4096]], cells]


def check_rocq(linked, probe, payload):
    lines = linked.split(b"\n")
    require(lines[:3] == [b"From Stdlib Require Import ZArith.",
                          b"From stdpp Require Import bitvector.definitions.",
                          b"Local Open Scope Z_scope."] and lines[19:] == [b""], "Rocq module")
    cells = {c[0]: c[1] for c in probe[2] if len(c) > 1}
    for i, line in enumerate(lines[3:19]):
        addr = B+i if i < 8 else U+i-8
        match = re.fullmatch(rf"Definition byte{i} : bv 8 := Z_to_bv 8 0x([0-9a-f]{{2}})\.",
                             line.decode("ascii"))
        require(match and int(match[1], 16) == payload[i] == cells[addr], f"byte{i} at {addr:#x}")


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

    expect(f"command trap-assemble {zig} -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
           "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o trap.o trap.s")
    stage("trap-assemble")
    object_report = take("artifact trap.o ")
    expect(f"command trap-link {zig} ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
           "--fatal-warnings --strip-all -T ../../proof/k06/trap.ld -o trap.elf trap.o")
    stage("trap-link")
    elf_report = take("artifact trap.elf ")
    disk = take("disk linked ")
    data = bytes.fromhex(disk)
    case, payload = disk_payload(data)
    require(object_report == f"{OBJECT_LENGTH} {OBJECT[case]}", "object identity")
    require(disk == data.hex() and sha(data) == ELF[case] and elf_report == f"{ELF_LENGTH} {ELF[case]}",
            "disk identity")
    raw = take("binding ")
    binding = json.loads(raw)
    require(isinstance(binding, str) and json.dumps(binding) == raw, "binding syntax")
    check_binding(data, binding)
    src = ROOT / "proof"
    source = b"\n".join((src / name).read_bytes() for name in
                        ("k04/Image.lean", "k04/Main.lean", "k06/Image.lean"))
    source = source.replace(b"-- INPUTS\n", binding.encode())
    expect(f"artifact Checked.lean {len(source)} {sha(source)}")
    expect(f"command check {lean} -j1 -t0 -DwarningAsError=true Checked.lean")
    names = [f"K04.{n}" for n in k05.K04] + ["K06.bounds", "K06.lookup_layout", "K06.linked_exact"]
    for name in names:
        if name in {"K04.source_bound", "K04.lookup_congr", "K06.bounds"}:
            expect(f"'{name}' does not depend on any axioms")
        else:
            expect(f"'{name}' depends on axioms: [propext, Quot.sound]")
    expect("transcription " + json.dumps(list(data)))
    probe = take("probe ")
    require(probe == json.dumps(expected_probe(case), separators=(",", ":")), "image lookup")
    stage("check")
    linked = linked_from_log(log)
    expect("rocq " + linked.hex())
    check_rocq(linked, json.loads(probe), payload)
    expect(f"artifact Bytes.v {len(linked)} {sha(linked)}")
    require(list(lines) == [""], "unexpected trailing output")
    return {"case": case, "trap.o": OBJECT[case], "trap.elf": ELF[case],
            "Checked.lean": sha(source), "Bytes.v": sha(linked)}


def main(step="K0.6", output=LINKED, build=build, audit_log=audit_log):
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=f"{step} trial image and transcript audit.")
    parser.add_argument("lean", type=Path)
    parser.add_argument("zig", type=Path)
    args = parser.parse_args()
    require(Path.cwd() == ROOT and not Path(".git").exists() and output.parent.is_dir()
            and not k04.OUT.exists() and not output.exists(), f"expected fresh {step} trial")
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
