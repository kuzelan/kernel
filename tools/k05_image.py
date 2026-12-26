"""K0.5 trial image and transcript audit. Run LEAN ZIG in a fresh trial copy."""

import argparse
import contextlib
import hashlib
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

LINKED = Path("build/k05/Linked.v")
PYTHON = "6cc907e4a022fefc843bcd93954eaf5a2cbfc77a095640bfadeeed96154190c5"
PINS = {
    "tools/k04.py": "1944261b146c292a42603247ea6dd6cb280c9924c60be23be7992abab4fe3560",
    "proof/k04/Image.lean": "fec2a94bc16b8bafb978004411c923f318a9a151303a4ad25c96eb0953cb07f4",
    "proof/k04/Main.lean": "fcaffe8436a85b01a49f25e621cf5d15a5a532d9f70f0df3c02c859a9044e8c7",
}
OBJECT = "bf948e3b4b50f507505769f0411a5bf483264125f286a99a1d8984d45c6fdbfa"
ELF = "6bffd82abc4d6bdf97b3e0cf5484056c6dc178d3b18c3e0f7de9f3565538792a"
K04 = """field_step readLE_exact parse_exact header_exact flags_exact record_exact table_exact
extract_some_iff accept_exact reject_exact header_truncated table_truncated source_bound offset_rejected
unique_index overlap_rejected found_cover find_cover cell_exact lookup_exact lookup_present lookup_absent
image_exact field_congr declaration_congr transfer extract_congr lookup_congr""".split()
B, U = 0x80000000, 0x80001000


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rocq_input(probe):
    # Serialize only the file-backed cells, in the extractor's address order.
    _, _, cells = json.loads(probe)
    values = [c[1] for c in cells if len(c) == 4 and c[3] is not None]
    text = ("From Stdlib Require Import ZArith.\n"
            "From stdpp Require Import bitvector.definitions.\n"
            "Local Open Scope Z_scope.\n")
    for i, v in enumerate(values):
        text += f"Definition linked{i} : bv 8 := Z_to_bv 8 0x{v:02x}.\n"
    return text.encode()


def build(lean, zig, deadline):
    k04.OUT.mkdir()
    data = k04.link(zig, "entry", "k05", deadline)
    binding = k04.bind("linked", data)
    print("binding", json.dumps(binding))
    fixture = Path("proof/k05/Image.lean").read_bytes()
    require(fixture.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    source = k04.program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage("check", [lean, *k04.OPTIONS, "Checked.lean"], deadline)
    run.check_returncode()
    require((k04.OUT / "entry.elf").read_bytes() == data, "linked file changed")
    with LINKED.open("xb") as output:
        output.write(rocq_input(run.stdout.splitlines()[-1].removeprefix("probe ")))
    linked = LINKED.read_bytes()
    print("rocq", linked.hex())
    print("artifact Linked.v", len(linked), sha(linked))


# Independently check the transcript, including the bytes read back from disk.
# Only this single static fixture is in scope. Section data is outside K0.4.
def disk_payload(data):
    require(len(data) == 8552, "ELF length")
    require(struct.unpack_from("<16sHHIQQQIHHHHHH", data) == (
        b"\x7fELF\x02\x01\x01" + bytes(9), 2, 243, 1, B, 64, 8232, 0, 64, 56, 2, 64, 5, 4),
        "ELF header")
    for pos, expected in (
        (64, (1, 5, 4096, B, B, 8, 8, 4096)),
        (120, (1, 5, 8192, U, U, 4, 4096, 4096)),
    ):
        require(struct.unpack_from("<IIQQQQQQ", data, pos) == expected, f"load header at {pos}")
    # NULL, PROGBITS, PROGBITS, NOBITS, STRTAB. No relocation or dynamic sections.
    kinds = [struct.unpack_from("<I", data, 8232 + 64*i + 4)[0] for i in range(5)]
    require(kinds == [0, 1, 1, 8, 3], "unexpected section type")
    return data[4096:4104] + data[8192:8196]


def check_binding(data, binding):
    match = re.fullmatch(rf"def linked : File := unpack {len(data)} \[(.+)\]\n", binding)
    require(match, "linked definition")
    words = match[1].split(", ")
    require(len(words) == (len(data)+127)//128, "binding length")
    for i, word in enumerate(words):
        chunk = data[i*128:i*128+128]
        require(re.fullmatch(r"0x[0-9a-f]+", word) and int(word, 16).bit_length() <= 8*len(chunk)
                and int(word, 16).to_bytes(len(chunk), "little") == chunk, f"binding word {i}")


def expected_probe():
    # Independent fixed predictions, never fed to the proof or Rocq generator.
    cells = [[B-1]]
    for i, v in enumerate([0x73, 0, 0x20, 0x30, 0x13, 0, 0, 0]):
        cells.append([B+i, v, 5, 4096+i])
    cells.extend([a] for a in range(B+8, U))
    for i, v in enumerate([0x93, 2, 0xa0, 2]):
        cells.append([U+i, v, 5, 8192+i])
    cells.extend([a, 0, 5, None] for a in range(U+4, U+4096))
    cells.append([U+4096])
    return [B, [[5, 4096, B, 8, 8, 4096], [5, 8192, U, 4, 4096, 4096]], cells]


def check_rocq(linked, probe, payload):
    lines = linked.split(b"\n")
    require(lines[:3] == [b"From Stdlib Require Import ZArith.",
                          b"From stdpp Require Import bitvector.definitions.",
                          b"Local Open Scope Z_scope."] and lines[15:] == [b""], "Rocq module")
    cells = {c[0]: c[1] for c in probe[2] if len(c) > 1}
    for i, line in enumerate(lines[3:15]):
        addr = B+i if i < 8 else U+i-8
        match = re.fullmatch(rf"Definition linked{i} : bv 8 := Z_to_bv 8 0x([0-9a-f]{{2}})\.",
                             line.decode("ascii"))
        require(match and int(match[1], 16) == payload[i] == cells[addr], f"linked{i} at {addr:#x}")


def linked_from_log(log):
    """Recover the exact source for universal replay after audit_log succeeds."""
    matches = re.findall(r"^rocq ([0-9a-f]+)$", log, re.MULTILINE)
    require(len(matches) == 1, "Rocq input count")
    return bytes.fromhex(matches[0])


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

    expect(f"command entry-assemble {zig} -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
           "-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o entry.o entry.s")
    stage("entry-assemble")
    expect(f"artifact entry.o 632 {OBJECT}")
    expect(f"command entry-link {zig} ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
           "--fatal-warnings --strip-all -T ../../proof/k05/entry.ld -o entry.elf entry.o")
    stage("entry-link")
    expect(f"artifact entry.elf 8552 {ELF}")
    disk = take("disk linked ")
    data = bytes.fromhex(disk)
    payload = disk_payload(data)
    require(disk == data.hex() and sha(data) == ELF, "disk identity")
    raw = take("binding ")
    binding = json.loads(raw)
    require(isinstance(binding, str) and json.dumps(binding) == raw, "binding syntax")
    check_binding(data, binding)
    src = ROOT / "proof"
    source = b"\n".join((src / name).read_bytes() for name in
                        ("k04/Image.lean", "k04/Main.lean", "k05/Image.lean"))
    source = source.replace(b"-- INPUTS\n", binding.encode())
    expect(f"artifact Checked.lean {len(source)} {sha(source)}")
    expect(f"command check {lean} -j1 -t0 -DwarningAsError=true Checked.lean")
    names = [f"K04.{n}" for n in K04] + ["K05.bounds", "K05.lookup_layout", "K05.linked_exact"]
    for name in names:
        if name in {"K04.source_bound", "K04.lookup_congr", "K05.bounds"}:
            expect(f"'{name}' does not depend on any axioms")
        else:
            expect(f"'{name}' depends on axioms: [propext, Quot.sound]")
    expect("transcription " + json.dumps(list(data)))
    probe = take("probe ")
    require(probe == json.dumps(expected_probe(), separators=(",", ":")), "image lookup")
    stage("check")
    linked = linked_from_log(log)
    expect("rocq " + linked.hex())
    check_rocq(linked, json.loads(probe), payload)
    expect(f"artifact Linked.v {len(linked)} {sha(linked)}")
    require(list(lines) == [""], "unexpected trailing output")
    return {"entry.o": OBJECT, "entry.elf": ELF, "Checked.lean": sha(source), "Linked.v": sha(linked)}


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("zig", type=Path)
    args = parser.parse_args()
    require(Path.cwd() == ROOT and not Path(".git").exists() and LINKED.parent.is_dir()
            and not k04.OUT.exists() and not LINKED.exists(), "expected fresh K0.5 trial")
    require((platform.system(), platform.machine(), sys.version_info[:3]) ==
            ("Darwin", "arm64", (3, 15, 2)), "expected ARM64 macOS and Python 3.15.2")
    k04.pin(Path(sys.executable), PYTHON)
    k04.pin(args.lean, k04.LEAN)
    k04.pin(args.zig, k04.ZIG)
    for name, pin in PINS.items():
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
