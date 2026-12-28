"""Build one K0.12 trial, with the earlier Rocq proofs, inside a disposable ./dev copy. Use k12_verify.py for audit."""

import argparse
from functools import partial
import json
from pathlib import Path
import re
import sys
import traceback
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from k03_pins import SWITCH
from k03_verify import require
import k05
import k06
import k07
import k09
import k10
import k12_externs as universal

PROOF = Path("build/k12")
# Each control changes one line of a proof source and breaks one obligation in these two modules.
CHANGES = {"width": ("Table", '  ("LD",  "............ ..... 011 ..... 0000011", (8, false));\n', ""),
           "vector": ("Pair", "Definition other_vector (t : Z) := t.\n", "Definition other_vector (t : Z) := t + 4.\n")}
CONTROLS = {"width": ("Covered", "UniversalCovered"), "vector": ("Matched", "UniversalMatched")}
THEOREMS = {"Partition": ("decodes", "decodes_load", "sret_refused"), "Supply": ("supply_complete",),
            "OneLoad": ("load_step",), "Pair": ("load_shows", "load_pair"),
            "Witness": ("machines_related", "machines_differ")}
OBLIGATIONS = {"Covered": ("coverage_required",), "Matched": ("matching_required",)}
FIELDS = "base machine instbits result_kind pc privilege mstatus rd mcause mepc mtval writes event_count".split()
# funct3, rd, rs1, x5 relative to the window or absolute, and the offset, in the order of the specification's table.
RELATIVE = [*((f, 10, 5, 256, 0) for f in range(7)), *((3, 10, 5, 256, o) for o in range(1, 8)),
            *((3, 10, 5, 4096, o) for o in range(-8, 1)), *((2, 10, 5, 4096, o) for o in range(-4, 0)),
            *((1, 10, 5, 4096, o) for o in (-2, -1)), (3, 10, 5, 0, -4), (3, 10, 5, 0, -1), (1, 10, 5, 0, -1),
            (2, 0, 5, 256, 0), (2, 10, 0, 256, 0), (2, 5, 5, 256, 0)]
ABSOLUTE = [(3, 10, 5, 2**64 - 8, 16), (3, 10, 5, 0, 0), (3, 10, 5, 0x200bff8, 0)]


def prediction(control, b, mpie, second, funct, rd, rs1, x5, offset):
    """One load by the specification: the fields and then address, size and value of each piece that is read."""
    size, u, end = 1 << funct % 4, b + 4096, b + 8192
    word = offset % 4096 << 20 | rs1 << 15 | funct << 12 | rd << 7 | 3
    a = ((x5 if rs1 else 0) + offset) % 2**64
    piece = size
    while a % piece:
        piece //= 2

    def byte(at):
        o = at - u
        return word >> 8 * o & 255 if o < 4 else 128 + (7 * o + o // 256) % 128

    reads, blamed = [], None
    for at in range(a, a + size, piece):
        if not u <= at <= end - piece:
            blamed = at
            break
        reads.append((at, piece, sum(byte(at + i) << 8 * i for i in range(piece))))
    k, sampled = len(reads), 2 if second else 0  # the second machine's sample leaves mip as it was
    if blamed is None:
        value = sum(byte(a + i) << 8 * i for i in range(size))
        if funct < 4 and value >> 8 * size - 1:
            value += 2**64 - 2**(8 * size)
        fields = [0, u + 4, 0, 0x200000080 if mpie else 0x200000000, value if rd else 0,
                  2 if second else 0x8000000000000007, b + 8 if second else b + 4, 3 if second else 1,
                  7 - (rd == 0), 71 + 6 * k - (rd == 0) - (rs1 == 0) - sampled]
    else:
        vector = b + 36 + (4 if second and control == "vector" else 0)
        fields = [1, vector, 3, 0x200000000, x5 if rd == 5 else rd, 5, u, blamed, 18,
                  178 + 6 * k - (rs1 == 0) - sampled]
    return [b, int(second), word, *fields, *(value for read in reads for value in read)]


def predictions(control):
    return [prediction(control, b, mpie, second, funct, rd, rs1, x5 + start, offset)
            for b, mpie in ((0x80000000, True), (0x87dfe000, False)) for second in (False, True)
            for cases, start in ((RELATIVE, b + 4096), (ABSOLUTE, 0)) for funct, rd, rs1, x5, offset in cases]


def observations(output, control):
    """Read the Rocq evaluation: each load on both machines at both bases."""
    evaluations = re.findall(r"^     = (\[\[[\d;\s\[\]]+\]\])\s*\n     : list \(list Z\)$", output, re.M)
    require(len(evaluations) == len(re.findall(r"^     = ", output, re.M)) == 1, "missing or unexpected witness")
    printed, wanted = json.loads(evaluations[0].replace(";", ",")), predictions(control)
    require(len(printed) == len(wanted), "missing or unexpected load")
    results, width = [], len(FIELDS)
    for n, (seen, row) in enumerate(zip(printed, wanted, strict=True)):
        require(len(seen) >= width, f"load {n} has only {len(seen)} fields")
        for key, found, value in zip(FIELDS, seen, row):
            require(found == value, f"load {n} {key}: {found} != {value}")
        require(seen[width:] == row[width:], f"load {n} reads: {seen[width:]} != {row[width:]}")
        results.append(dict(zip(FIELDS, seen), reads=[seen[i:i + 3] for i in range(width, len(seen), 3)]))
    return results


def rejection(control, module, source, code, output):
    """Accept only the missing word 0x3003, or the two trap vectors in the faulting case."""
    if control == "width":
        k07.rejection(module, source, code, output, "  - vm_compute. clear. reflexivity.", 1, '"[]" with "[12291]"',
                      "coverage_required")
        return
    lines, proof = source.splitlines(), "    clear. unfold other_vector. reflexivity."
    require(lines.count(proof) == 1, "missing fixed proof")
    start = proof.index("reflexivity")
    wanted = (f'File "./{module}.v", line {lines.index(proof) + 1}, characters {start}-{start + 11}: Error: '
              'In environment t : Z Unable to unify "Z_to_bv 64 t" with "Z_to_bv 64 (t + 4)".')
    require(code == 1 and " ".join(output.split()) == wanted, f"{module}: expected only matching_required rejection")


def shape(control):
    """What k09.replay and k09_verify.audit_step need to know of one trial. Only the clean one contains K0.10."""
    prior = k09 if control else k10
    restated = {"Universal" + name: theorems for name, theorems in OBLIGATIONS.items()}
    fixed = "Denied" if control else "Once"
    earlier = (*prior.universal.PRIOR, *prior.universal.MODULES, fixed)

    def sources(*linked):
        result = prior.sources(*linked)
        for name in (*universal.MODULES, *universal.FIXED):
            result[name] = Path(f"proof/k12/{name}.v").read_text()
        if control:
            name, old, new = CHANGES[control]
            require(result[name].count(old) == 1, "expected one line to change")
            result[name] = result[name].replace(old, new)
        return result

    def witnesses(stage, output, _):
        """K0.12 prints its rows in Witness. Universal has those of the earlier steps before them."""
        last = "load_witness" if control else "timer_witness"
        before, mark, rest = output.partition(f"\n{last}\n") if stage == "Universal" else (output, "", output)
        require(mark or stage != "Universal", "Universal: missing earlier witness")
        if stage != "Witness":
            prior.witnesses(stage, before, None)
        return observations(rest, control) if stage in ("Witness", "Universal") else None

    def folder(stage):
        return PROOF if stage in (*universal.MODULES, *universal.FIXED) else prior.folder(stage)

    def command(stage, cache, lean, root):
        if folder(stage) != PROOF:
            return prior.command(stage, cache, lean, root)
        return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv",
                       "-R", root / k05.PROOF, "K05", "-R", root / k06.PROOF, "K06", "-R", root / k07.PROOF, "K07",
                       "-R", root / k09.PROOF, "K09", "-R", ".", "K12", stage + ".v"]

    return SimpleNamespace(
        CONTROLS=CONTROLS, RESTATED={**prior.RESTATED, **restated}, IMAGES=prior.IMAGES,
        STAGES=(*prior.IMAGES, *earlier, *universal.MODULES, *universal.FIXED, "Universal", *prior.RESTATED, *restated),
        WITNESSED=(*prior.WITNESSED, "Witness"), FOLDERS=(PROOF, *prior.FOLDERS),
        CHECKED={**prior.CHECKED, **THEOREMS, **OBLIGATIONS, **restated,
                 "Universal": (*prior.CHECKED["Universal"], *sum(THEOREMS.values(), ()))},
        MODULES=(*earlier, *universal.MODULES, *universal.FIXED), assemblies=lambda _: prior.assemblies(None),
        cases=lambda _: prior.cases(None), sources=sources, witnesses=witnesses, rejection=rejection, folder=folder,
        command=command, universal=SimpleNamespace(generate=universal.generate,
                                                   bindings=partial(universal.bindings, whole=not control)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--control", choices=CONTROLS, help="omit LD from the table, or move one run's trap vector")
    args = parser.parse_args()
    return k07.limited((args.cache, args.lean),
                       lambda trial: k09.replay(shape(args.control), args.cache, args.lean, args.control, trial))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for the semantic rejections.
