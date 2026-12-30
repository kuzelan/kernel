"""K1.8 trial images and transcript audit. Run LEAN ZIG in a fresh trial copy."""

from itertools import zip_longest
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k04
import k05_image
from k05_image import check_binding, linked_from_log, require, sha
import k06_image

SOURCE = Path("kernel/slot.s")
OUT = Path("build/k1-image")  # the same trial has the files of K0.9 and K0.10 in other folders
FILES = Path("build/k1/SlotFiles.v")
LEAN_FILES = ("k04/Image.lean", "k04/Main.lean", "k09/Pages.lean", "k1/Image.lean")
# The routine, and the words that each control changes, predicted without the assembler.
WORDS = (0x0ff00293, 0x00829293, 0x00859313, 0x3a02b073, 0x3b151073, 0x3a032073, 0x3a0023f3,
         0x0053f3b3, 0x00639863, 0x3b1023f3, 0x00a39463, 0x00008067, 0x0000006f)
CHANGES = {"normal": {}, "lane": {1: 0x01029293, 2: 0x01059313}, "early": {4: 0x3a032073, 5: 0x3b151073},
           "blind": {10: 0x00739463}, "always": {10: 0x00738463}}
# Where each file has these words, and the length and digest of the normal one. A control may change nothing else.
PARTS = {"slot.o": (64, 520, "10f7e8164f148b529c978c0a3d713fe4aea04cfcc08f4f0f1bdd901bd46bec61"),
         "linked.elf": (4096, 4360, "65c2021d0e537a8874916ef02f0c4581c21ec170e70281a6dfc58bba0e618109"),
         "high.elf": (4044, 4312, "d4d609887b8789183862dc7dcda80ec83beb15b2422b95b202b2e38489b704f9")}
BASES = {"linked": 0x80000000, "high": 0x87dfffcc}


def code(case):
    return b"".join(CHANGES[case].get(n, word).to_bytes(4, "little") for n, word in enumerate(WORDS))


def commands(lean, zig):
    """The tools in order, with the file that each has to write."""
    yield "slot-assemble", [
        zig, "-cc1as", "-triple", "riscv64-unknown-elf", "-target-cpu", "generic-rv64", "-target-feature", "-c",
        "-target-feature", "-relax", "-target-abi", "lp64", "-filetype", "obj", "-o", "slot.o", "slot.s"], "slot.o"
    for name, base in BASES.items():
        yield f"{name}-link", [
            zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none", "--fatal-warnings",
            "--strip-all", f"--defsym=base={base:#x}", "-T", "../../proof/k1/slot.ld", "-o", f"{name}.elf",
            "slot.o"], f"{name}.elf"
    yield "check", [lean, *k04.OPTIONS, "Checked.lean"], None


def checked(binding):
    source = b"\n".join((ROOT / "proof" / name).read_bytes() for name in LEAN_FILES)
    require(source.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    return source.replace(b"-- INPUTS\n", binding.encode())


HEADER = "From Stdlib Require Import ZArith List.\nImport ListNotations.\nLocal Open Scope Z_scope.\n"


def rocq_input(probes):
    """The bytes that the extractor found, in the order of their addresses."""
    text = HEADER
    for name, probe in probes.items():
        entry, _, cells = json.loads(probe)
        values = "; ".join(f"{cell[1]:#04x}" for cell in cells if len(cell) == 4)
        text += f"Definition slot_{name}_entry := {entry:#x}.\nDefinition slot_{name}_bytes := [{values}].\n"
    return text.encode()


def build(lean, zig, deadline):
    k04.OUT.mkdir()
    (k04.OUT / "slot.s").write_bytes(SOURCE.read_bytes())
    *links, (check, prove, _) = commands(lean, zig)
    for name, command, _ in links:
        k04.stage(name, command, deadline)
    data = {file: k04.artifact(file) for _, _, file in links}
    print("disk", "slot.o", data["slot.o"].hex())
    binding = "".join(k04.bind(name, data[f"{name}.elf"]) for name in BASES)
    print("binding", json.dumps(binding))
    source = checked(binding)
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage(check, prove, deadline)
    run.check_returncode()
    require(all((k04.OUT / file).read_bytes() == found for file, found in data.items()), "linked file changed")
    lines = run.stdout.splitlines()[-len(BASES):]
    with FILES.open("xb") as target:
        target.write(rocq_input({name: line.removeprefix(f"probe {name} ")
                                 for name, line in zip(BASES, lines, strict=True)}))
    linked = FILES.read_bytes()
    print("rocq", linked.hex())
    print("artifact SlotFiles.v", len(linked), sha(linked))


def case_of(file, data):
    """The case that one file has. With the words of the routine put back it has to be the normal file."""
    start, length, digest = PARTS[file]
    size = len(code("normal"))
    cases = [case for case in CHANGES if data[start:start + size] == code(case)]
    require(len(cases) == 1, f"other instructions in {file}")
    normal = data[:start] + code("normal") + data[start + size:]
    require(len(data) == length and sha(normal) == digest, f"identity of {file}")
    return cases[0]


def expected_probe(case, name):
    base, start, found = BASES[name], PARTS[f"{name}.elf"][0], code(case)
    cells = [[base - 1], *([base + n, byte, 5, start + n] for n, byte in enumerate(found)), [base + len(found)]]
    return json.dumps([base, [[5, start, base, len(found), len(found), 4096]], cells], separators=(",", ":"))


def expected_rocq(case):
    """The same module, from the fixed bases and words alone. So a mistake in rocq_input shows."""
    values = "; ".join(f"{byte:#04x}" for byte in code(case))
    parts = (f"Definition slot_{name}_entry := {base:#x}.\nDefinition slot_{name}_bytes := [{values}].\n"
             for name, base in BASES.items())
    return (HEADER + "".join(parts)).encode()


def transcript(case, disk, binding, lean, zig):
    """What build prints for these files, line by line, without the times."""
    def artifact(file, data):
        return f"artifact {file} {len(data)} {sha(data)}"

    *links, (check, prove, _) = commands(lean, zig)
    for name, command, _ in links:
        yield " ".join(["command", name, *map(str, command)])
        yield f"stage {name} 0"
    for file, data in disk.items():
        yield artifact(file, data)
    for file, data in disk.items():
        yield f"disk {file.removesuffix('.elf')} {data.hex()}"
    yield f"binding {json.dumps(binding)}"
    yield artifact("Checked.lean", checked(binding))
    yield " ".join(["command", check, *map(str, prove)])
    for name in (*(f"K04.{name}" for name in k05_image.K04), "Pages.bases", "Pages.lookup_layout", "K1.lookup_layout",
                 "K1.linked_exact"):
        axioms = "propext" if name == "Pages.bases" else "propext, Quot.sound"
        yield (f"'{name}' does not depend on any axioms" if name in ("K04.source_bound", "K04.lookup_congr")
               else f"'{name}' depends on axioms: [{axioms}]")
    for name in BASES:
        yield f"transcription {name} {json.dumps(list(disk[name + '.elf']))}"
    for name in BASES:
        yield f"probe {name} {expected_probe(case, name)}"
    yield f"stage {check} 0"
    yield "rocq " + expected_rocq(case).hex()
    yield artifact("SlotFiles.v", expected_rocq(case))


def audit_log(log, lean, zig):
    """Find the case from the bytes of the files. Everything else in the transcript follows from it."""
    def found(prefix):
        lines = [line.removeprefix(prefix) for line in log.splitlines() if line.startswith(prefix)]
        require(len(lines) == 1, f"expected one line {prefix}")
        return lines[0]

    disk = {file: bytes.fromhex(found(f"disk {file.removesuffix('.elf')} ")) for file in PARTS}
    cases = {case_of(file, data) for file, data in disk.items()}
    require(len(cases) == 1, "the files hold different routines")
    case, binding = cases.pop(), json.loads(found("binding "))
    for name, part in zip(BASES, binding.splitlines(keepends=True), strict=True):
        require(part.startswith(f"def {name} : "), "definition order")
        check_binding(disk[f"{name}.elf"], part.replace(f"def {name} : ", "def linked : ", 1))
    timed = re.compile(r"^(stage \S+ 0) (\d+\.\d{6})$", re.M)
    require(all(0 < float(time) <= 1800 for _, time in timed.findall(log)), "times")
    for line, wanted in zip_longest(timed.sub(r"\1", log).splitlines(), transcript(case, disk, binding, lean, zig)):
        require(line == wanted, f"transcript: expected {str(wanted)[:60]}")
    require(linked_from_log(log) == expected_rocq(case), "Rocq module")
    return {"case": case, "Checked.lean": sha(checked(binding)), "SlotFiles.v": sha(expected_rocq(case))}


if __name__ == "__main__":
    k04.OUT = OUT
    k06_image.main("K1.8", FILES, build, audit_log)
