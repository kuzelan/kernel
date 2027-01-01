"""K1 trial images and transcript audit. Run LEAN ZIG [switch|commit] in a fresh trial copy."""

from dataclasses import dataclass
from functools import partial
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

LEAN_FILES = ("k04/Image.lean", "k04/Main.lean", "k09/Pages.lean", "k1/Image.lean")


@dataclass(frozen=True)
class Routine:
    """One object and its predicted words, including the changes for each control."""
    step: str
    source: Path
    OUT: Path
    FILES: Path
    bases: dict
    words: tuple
    changes: dict
    parts: dict  # offset of the code, length and digest of each normal file
    entry: tuple = ()
    edits: tuple = ()  # changes to the layout in K1's part of the Lean input
    includes: tuple = ()  # private copies prepared by the trial

    def audit_log(self, log, lean, zig):
        return audit_log(log, lean, zig, self)


SLOT = Routine(
    "K1.8", Path("kernel/slot.s"), Path("build/k1-image"), Path("build/k1/SlotFiles.v"),
    {"linked": 0x80000000, "high": 0x87dfffcc},
    (0x0ff00293, 0x00829293, 0x00859313, 0x3a02b073, 0x3b151073, 0x3a032073, 0x3a0023f3,
     0x0053f3b3, 0x00639863, 0x3b1023f3, 0x00a39463, 0x00008067, 0x0000006f),
    {"normal": {}, "lane": {1: 0x01029293, 2: 0x01059313}, "early": {4: 0x3a032073, 5: 0x3b151073},
     "blind": {10: 0x00739463}, "always": {10: 0x00738463}},
    {"slot.o": (64, 520, "10f7e8164f148b529c978c0a3d713fe4aea04cfcc08f4f0f1bdd901bd46bec61"),
     "linked.elf": (4096, 4360, "65c2021d0e537a8874916ef02f0c4581c21ec170e70281a6dfc58bba0e618109"),
     "high.elf": (4044, 4312, "d4d609887b8789183862dc7dcda80ec83beb15b2422b95b202b2e38489b704f9")})


def layout(length, offset, high):
    """Adapt the slot layout and both probes, including the byte at each side."""
    return ((b"52 bytes", f"{length} bytes".encode(), 1), (b"List.range 52", f"List.range {length}".encode(), 1),
            (b"List.range 54", f"List.range {length + 2}".encode(), 2), (b"4044", str(offset).encode(), 7),
            (b"0x87dfffcc", hex(high).encode(), 3), (b"0x87dfffcb", hex(high - 1).encode(), 1))


SWITCH = Routine(
    "K1.10", Path("kernel/switch.s"), Path("build/switch-image"), Path("build/k1/SwitchFiles.v"),
    {"linked": 0x80000000, "high": 0x87dfff7c},
    (0x3a001073, 0x3a201073, 0x3b051073, 0x3b159073, 0x3b261073, 0x3b369073, 0x3b471073, 0x3b579073,
     0x3b681073, 0x3b789073, 0x3a029073, 0x3a0023f3, 0x04539863, 0x3a2023f3, 0x04039463, 0x3b0023f3,
     0x04a39063, 0x3b1023f3, 0x02b39c63, 0x3b2023f3, 0x02c39863, 0x3b3023f3, 0x02d39463, 0x3b4023f3,
     0x02e39063, 0x3b5023f3, 0x00f39c63, 0x3b6023f3, 0x01039863, 0x3b7023f3, 0x01139463, 0x00008067, 0x0000006f),
    {"normal": {}, "retained": {0: 0x3a002073, 10: 0x3a02a073, 12: 0x04739863},
     "stale": {5: 0x3b302073, 22: 0x02739463}, "upper": {1: 0x3a202073, 14: 0x04739463},
     "bytesfirst": {2: 0x3a029073, 3: 0x3b051073, 4: 0x3b159073, 5: 0x3b261073, 6: 0x3b369073,
                    7: 0x3b471073, 8: 0x3b579073, 9: 0x3b681073, 10: 0x3b789073},
     "rejectfirst": {12: 0x04738863}},
    {"switch.o": (64, 600, "91c997eb88a2d3930c146db4df4b96395057cba5a6a959074c0a2799f0e6bac5"),
     "linked.elf": (4096, 4440, "f5cea9f615bbdf7566753a168a8a91a3ec3649192dc277f7761d7e18b70f60ea"),
     "high.elf": (3964, 4312, "5cf3aeba12bfdfc6b7266aeebec28c1fb4c587fea9372227dcea596f108a9c20")},
    ("-e", "switch_window"), layout(132, 3964, 0x87dfff7c))

COMMIT = Routine(
    "K1.11", Path("kernel/commit.s"), Path("build/commit-image"), Path("build/k1/CommitFiles.v"),
    {"linked": 0x80000000, "high": 0x87dfff24},
    (0x34001073, 0x00000317, 0x05030313, 0x30531073, 0x00008313, 0x000023b7, 0xb1d38393, 0x00100e13,
     0x03c28263, 0x01039393, 0x00200e13, 0x01c28c63, 0x191923b7, 0xb1d38393, 0x02039393, 0x00300e13,
     0x01c29a63, 0x00038293, 0x010000ef, 0x340e1073, 0x00030067, 0x0000006f) + SWITCH.words,
    {"normal": {}, "unmarked": {0: 0x34002073}, "oldvec": {3: 0x30502073},
     "markfirst": {18: 0x340e1073, 19: 0x00c000ef}, "anyrole": {16: 0x01ce1a63},
     "noclear": {22: SWITCH.changes["retained"][0]},
     "accrue": {22 + n: word for n, word in SWITCH.changes["retained"].items()}},
    {"commit.o": (64, 784, "1e188a0e2c8198a511d918845896119a6900067889f26a6d9d9ab4e07c1204d9"),
     "linked.elf": (4096, 4528, "4900490dc0e7d39b22428e6ac9b6cd0c7b498db47a2caac6c516aeee47a669f8"),
     "high.elf": (3876, 4312, "02de88b4113ced05040ce6d971617d258f3418b30dd9b5625152bde51033ae9f")},
    ("-e", "commit_window"), layout(220, 3876, 0x87dfff24), (Path("build/switch.s"),))


def code(case, routine=SLOT):
    return b"".join(routine.changes[case].get(n, word).to_bytes(4, "little") for n, word in enumerate(routine.words))


def commands(lean, zig, routine=SLOT):
    """The tools in order, with the file that each has to write."""
    obj = routine.source.with_suffix(".o").name
    yield f"{routine.source.stem}-assemble", [
        zig, "-cc1as", "-triple", "riscv64-unknown-elf", "-target-cpu", "generic-rv64", "-target-feature", "-c",
        "-target-feature", "-relax", "-target-abi", "lp64", "-filetype", "obj", "-o", obj, routine.source.name], obj
    for name, base in routine.bases.items():
        yield f"{name}-link", [
            zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none", "--fatal-warnings",
            "--strip-all", f"--defsym=base={base:#x}", *routine.entry, "-T", "../../proof/k1/slot.ld",
            "-o", f"{name}.elf", obj], f"{name}.elf"
    yield "check", [lean, *k04.OPTIONS, "Checked.lean"], None


def checked(binding, routine=SLOT):
    parts = [(ROOT / "proof" / name).read_bytes() for name in LEAN_FILES]
    for old, new, count in routine.edits:
        require(parts[-1].count(old) == count, f"unexpected count of {old!r} in K1")
        parts[-1] = parts[-1].replace(old, new)
    source = b"\n".join(parts)
    require(source.count(b"-- INPUTS\n") == 1, "missing or ambiguous file binding")
    return source.replace(b"-- INPUTS\n", binding.encode())


HEADER = "From Stdlib Require Import ZArith List.\nImport ListNotations.\nLocal Open Scope Z_scope.\n"


def rocq_input(probes, routine=SLOT):
    """The bytes that the extractor found, in the order of their addresses."""
    text, prefix = HEADER, routine.source.stem
    for name, probe in probes.items():
        entry, _, cells = json.loads(probe)
        values = "; ".join(f"{cell[1]:#04x}" for cell in cells if len(cell) == 4)
        text += f"Definition {prefix}_{name}_entry := {entry:#x}.\nDefinition {prefix}_{name}_bytes := [{values}].\n"
    return text.encode()


def build(lean, zig, deadline, routine=SLOT):
    k04.OUT.mkdir()
    for source in (routine.source, *routine.includes):
        (k04.OUT / source.name).write_bytes(source.read_bytes())
    *links, (check, prove, _) = commands(lean, zig, routine)
    for name, command, _ in links:
        k04.stage(name, command, deadline)
    data = {file: k04.artifact(file) for _, _, file in links}
    obj = links[0][2]
    print("disk", obj, data[obj].hex())
    binding = "".join(k04.bind(name, data[f"{name}.elf"]) for name in routine.bases)
    print("binding", json.dumps(binding))
    source = checked(binding, routine)
    (k04.OUT / "Checked.lean").write_bytes(source)
    require(k04.artifact("Checked.lean") == source, "checker write mismatch")
    run = k04.stage(check, prove, deadline)
    run.check_returncode()
    require(all((k04.OUT / file).read_bytes() == found for file, found in data.items()), "linked file changed")
    lines = run.stdout.splitlines()[-len(routine.bases):]
    with routine.FILES.open("xb") as target:
        probes = {name: line.removeprefix(f"probe {name} ") for name, line in zip(routine.bases, lines, strict=True)}
        target.write(rocq_input(probes, routine))
    linked = routine.FILES.read_bytes()
    print("rocq", linked.hex())
    print("artifact", routine.FILES.name, len(linked), sha(linked))


def case_of(file, data, routine=SLOT):
    """The case that one file has. With the words of the routine put back it has to be the normal file."""
    start, length, digest = routine.parts[file]
    size = len(code("normal", routine))
    cases = [case for case in routine.changes if data[start:start + size] == code(case, routine)]
    require(len(cases) == 1, f"other instructions in {file}")
    normal = data[:start] + code("normal", routine) + data[start + size:]
    require(len(data) == length and sha(normal) == digest, f"identity of {file}")
    return cases[0]


def expected_probe(case, name, routine=SLOT):
    base, start, found = routine.bases[name], routine.parts[f"{name}.elf"][0], code(case, routine)
    cells = [[base - 1], *([base + n, byte, 5, start + n] for n, byte in enumerate(found)), [base + len(found)]]
    return json.dumps([base, [[5, start, base, len(found), len(found), 4096]], cells], separators=(",", ":"))


def expected_rocq(case, routine=SLOT):
    """The same module, from the fixed bases and words alone. So a mistake in rocq_input shows."""
    prefix = routine.source.stem
    values = "; ".join(f"{byte:#04x}" for byte in code(case, routine))
    parts = (f"Definition {prefix}_{name}_entry := {base:#x}.\nDefinition {prefix}_{name}_bytes := [{values}].\n"
             for name, base in routine.bases.items())
    return (HEADER + "".join(parts)).encode()


def transcript(case, disk, binding, lean, zig, routine=SLOT):
    """What build prints for these files, line by line, without the times."""
    def artifact(file, data):
        return f"artifact {file} {len(data)} {sha(data)}"

    *links, (check, prove, _) = commands(lean, zig, routine)
    for name, command, _ in links:
        yield " ".join(["command", name, *map(str, command)])
        yield f"stage {name} 0"
    for file, data in disk.items():
        yield artifact(file, data)
    for file, data in disk.items():
        yield f"disk {file.removesuffix('.elf')} {data.hex()}"
    yield f"binding {json.dumps(binding)}"
    yield artifact("Checked.lean", checked(binding, routine))
    yield " ".join(["command", check, *map(str, prove)])
    for name in (*(f"K04.{name}" for name in k05_image.K04), "Pages.bases", "Pages.lookup_layout", "K1.lookup_layout",
                 "K1.linked_exact"):
        axioms = "propext" if name == "Pages.bases" else "propext, Quot.sound"
        yield (f"'{name}' does not depend on any axioms" if name in ("K04.source_bound", "K04.lookup_congr")
               else f"'{name}' depends on axioms: [{axioms}]")
    for name in routine.bases:
        yield f"transcription {name} {json.dumps(list(disk[name + '.elf']))}"
    for name in routine.bases:
        yield f"probe {name} {expected_probe(case, name, routine)}"
    yield f"stage {check} 0"
    yield "rocq " + expected_rocq(case, routine).hex()
    yield artifact(routine.FILES.name, expected_rocq(case, routine))


def audit_log(log, lean, zig, routine=SLOT):
    """Find the case from the bytes of the files. Everything else in the transcript follows from it."""
    def found(prefix):
        lines = [line.removeprefix(prefix) for line in log.splitlines() if line.startswith(prefix)]
        require(len(lines) == 1, f"expected one line {prefix}")
        return lines[0]

    disk = {file: bytes.fromhex(found(f"disk {file.removesuffix('.elf')} ")) for file in routine.parts}
    cases = {case_of(file, data, routine) for file, data in disk.items()}
    require(len(cases) == 1, "the files hold different routines")
    case, binding = cases.pop(), json.loads(found("binding "))
    for name, part in zip(routine.bases, binding.splitlines(keepends=True), strict=True):
        require(part.startswith(f"def {name} : "), "definition order")
        check_binding(disk[f"{name}.elf"], part.replace(f"def {name} : ", "def linked : ", 1))
    timed = re.compile(r"^(stage \S+ 0) (\d+\.\d{6})$", re.M)
    require(all(0 < float(time) <= 1800 for _, time in timed.findall(log)), "times")
    expected = transcript(case, disk, binding, lean, zig, routine)
    for line, wanted in zip_longest(timed.sub(r"\1", log).splitlines(), expected):
        require(line == wanted, f"transcript: expected {str(wanted)[:60]}")
    require(linked_from_log(log) == expected_rocq(case, routine), "Rocq module")
    return {"case": case, "Checked.lean": sha(checked(binding, routine)),
            routine.FILES.name: sha(expected_rocq(case, routine))}


if __name__ == "__main__":
    routine = SLOT
    if sys.argv[3:] in (["switch"], ["commit"]):
        routine = {"switch": SWITCH, "commit": COMMIT}[sys.argv.pop()]
    k04.OUT = routine.OUT
    k06_image.main(routine.step, routine.FILES, partial(build, routine=routine), routine.audit_log)
