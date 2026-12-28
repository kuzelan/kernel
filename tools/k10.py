"""Build one K0.10 trial, with all of K0.9, inside a disposable ./dev copy. Use k10_verify.py for audit."""

from pathlib import Path
import re
import sys
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
from k03_pins import SWITCH
from k03_verify import require
import k05
import k06
import k07
import k09
import k10_externs as universal
import k10_image

PROOF = Path("build/k10")
ASSEMBLY = Path("proof/k10/timer.s")
# Each control changes one instruction and breaks one obligation in these two modules.
CHANGES = {"drop": ("    csrrw x0, mepc, x5\n", "    addi x0, x0, 0\n"),
           "early": ("    jal x0, restore\n", "    jal x0, timer\n")}
CONTROLS = dict.fromkeys(CHANGES, ("Once", "UniversalOnce"))
THEOREMS = {"Timer": ("timer_runs", "one_interrupt", "other_ends"),
            "Quiet": ("resumes_quiet", "repeated_entry", "quiet_finish"),
            "Runs": ("linked_timer", "linked_traps", "timer_witness")}
OBLIGATIONS = ("one_call_required", "one_delivery_required", "linked_words_normal")
RESTATED = {**k09.RESTATED, "UniversalOnce": OBLIGATIONS}
# Not "timer": its log and that of Timer.v would be one file where names ignore case.
IMAGES = {**k09.IMAGES, "timer_image": (k10_image, k10_image.OUT)}
STAGES = (*IMAGES, *universal.PRIOR, *universal.MODULES, "Once", "Universal", *RESTATED)
WITNESSED = (*k09.WITNESSED, "Runs")
FOLDERS = (PROOF, *k09.FOLDERS)
CHECKED = {**k09.CHECKED, **THEOREMS, "Universal": (*k09.CHECKED["Universal"], *sum(THEOREMS.values(), ())),
           **dict.fromkeys(("Once", "UniversalOnce"), OBLIGATIONS)}
FIELDS = ("pc_before result_kind instbits fetch_privilege pc_after privilege_after x5 x10 x11 mip mtimecmp mtime "
          "mstatus mscratch mepc mcause mtval minstret mcycle retbool writes bus_operations event_count "
          "tick_events").split()
ARRIVALS, CALLS = range(15), range(22)
TIMER, LATER = 0x8000000000000007, 0x2004000


def assembly(control):
    source = ASSEMBLY.read_text()
    for old, _ in CHANGES.values():
        require(source.count(old) == 1, "expected one instruction to change")
    return source.replace(*CHANGES[control]) if control else source


def assemblies(control):
    return {**k09.assemblies(None), ASSEMBLY: assembly(control)}


def cases(control):
    return {**k09.cases(None), "timer_image": control or "normal"}


def sources(load, timer):
    result = k09.sources(load)
    result["TimerFiles"] = timer.decode()
    for name in (*universal.MODULES[1:], "Once"):
        result[name] = Path(f"proof/k10/{name}.v").read_text()
    return result


def predictions(control, b, pending, arrival):
    """The specification's tables as an interpreter of the program: one row per call, for the deadline 5."""
    pc, priv, x5, x10, x11 = b, 3, 5, 10, 11
    scratch, epc, cause, tval = 0, b + 4096, TIMER, 1
    retired, cycle, clock, deadline, rows = -1, 17, 4, 5, []
    for call in CALLS:
        if call == arrival:
            clock, cycle = clock + 1, cycle + 1
        before, at, ran, due, kind, writes = pc, pc - b, priv, clock >= deadline, 0, 7
        effects = 2 if due != bool(pending) else 0  # the sample changes the bit
        pending = 128 if due else 0
        if due and priv == 0:
            word, ran, kind, writes, cost = 0, 0, 3, 17, 55
            pc, priv, epc, cause, tval = b + 4, 3, pc, TIMER, 0
        else:
            pc += 4
            if at in (0, 48):
                word, writes, cost, pc, priv = 0x30200073, 13, 160, epc, 0
            elif at == 4:
                word, writes, cost, x5, scratch = 0x340292f3, 8, 143, scratch, x5
            elif at == 8:
                word, cost, x5 = 0x342022f3, 140, cause
            elif at == 12:
                word, writes, cost = 0x0002cc63, 6, 137
                if x5 >> 63:
                    writes, cost, pc = 7, 139, b + 36
            elif at == 16:
                word, cost, x5 = 0x341022f3, 140, epc
            elif at == 20:
                word, cost, x5 = 0x00428293, 138, x5 + 4
            elif at == 24 and control == "drop":
                word, writes, cost = 0x00000013, 6, 136
            elif at == 24:
                word, cost, epc = 0x34129073, 140, x5
            elif at == 28:
                word, cost, x10 = 0x12300513, 137, 291
            elif at == 32:
                word, cost, pc = (0x0040006f, 139, b + 36) if control == "early" else (0x00c0006f, 139, b + 44)
            elif at == 36:
                word, cost, x5 = 0x020042b7, 137, LATER
            elif at == 40:
                word, cost, deadline = 0x0052b023, 311, x5
            elif at == 44:
                word, cost, x5 = 0x340022f3, 140, scratch
            elif at == 4096:
                word, cost, x5 = 0x02a00293, 60, 42
            elif at == 4100:
                word, kind, writes, cost = 0x00000073, 1, 18, 90
                pc, priv, epc, cause, tval = b + 4, 3, before, 8, 0
            elif at == 4104:
                word, cost, x11 = 0x00000597, 61, before
            else:
                require(at == 4108, "no such instruction")
                word, cost, pc = 0x0000006f, 62, before
            retired += kind == 0
        rows.append([before, kind, word, ran, pc, priv, x5, x10, x11, pending, deadline, clock,
                     0x200000000 if priv else 0x200000080, scratch, epc, cause, tval, retired, cycle, 0,
                     writes, int(kind != 3), cost + effects, 7 if call == arrival else 0])
    return rows


def observations(output, control):
    """Read the Rocq evaluation: every arrival at the first base with mip 0 and at the second with 0x80."""
    evaluations = re.findall(r"^     = \[(\[[\d;\s\[\]]+\])\]\s*\n     : list \(list Z\)$", output, re.M)
    require(len(evaluations) == len(re.findall(r"^     = ", output, re.M)) == 1, "missing or unexpected witness")
    runs = [(b, pending, k) for b, pending in ((0x80000000, 0), (0x87dfe000, 128)) for k in ARRIVALS]
    printed = [[int(value) for value in row.split(";")] for row in re.findall(r"\[([^\[\]]+)\]", evaluations[0])]
    require([tuple(values[:3]) for values in printed] == runs, "missing or unexpected arrival")
    results, width = [], len(FIELDS)
    for (b, pending, k), values in zip(runs, printed, strict=True):
        require(len(values) == 3 + len(CALLS) * width, f"base {b:#x} arrival {k}: witness length")
        calls = []
        for call, wanted in enumerate(predictions(control, b, pending, k)):
            seen = values[3 + width * call:3 + width * (call + 1)]
            for key, found, value in zip(FIELDS, seen, wanted, strict=True):
                require(found == value, f"base {b:#x} arrival {k} call {call} {key}: {found} != {value}")
            calls.append(dict(zip(FIELDS, seen)))
        results.append(dict(base=b, incoming_mip=pending, arrival=k, calls=calls))
    return results


def witnesses(stage, output, control):
    """K0.10 prints its rows in Runs. Universal has K0.5's to K0.9's before them."""
    prior, mark, rest = output.partition("\nload_witness\n") if stage == "Universal" else (output, "", output)
    require(mark or stage != "Universal", "Universal: missing K0.9 witness")
    if stage != "Runs":
        k09.witnesses(stage, prior, None)
    return observations(rest, control) if stage in ("Runs", "Universal") else None


def rejection(control, module, source, code, output):
    """Accept only the control's counts, one for each arrival, in the obligation that it has to break."""
    counts, theorem = {"drop": ([2] * 15, "one_call_required"),
                       "early": ([1] * 3 + [0] * 12, "one_delivery_required")}[control]
    wanted, found = ('"[' + "; ".join(f"{n}%nat" for n in values) + ']"' for values in ([1] * 15, counts))
    k07.rejection(module, source, code, output, "    all: clear; vm_compute; reflexivity.", 2,
                  f"{wanted} with {found}", theorem)


def folder(stage):
    return PROOF if stage in (*universal.MODULES, "Once") else k09.folder(stage)


def command(stage, cache, lean, root):
    if stage == "timer_image":
        return Path("."), [sys.executable, "-I", "-B", "tools/k10_image.py", lean, cache / k05.ZIG]
    if folder(stage) != PROOF:
        return k09.command(stage, cache, lean, root)
    return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv",
                   "-R", root / k05.PROOF, "K05", "-R", root / k06.PROOF, "K06", "-R", root / k07.PROOF, "K07",
                   "-R", root / k09.PROOF, "K09", "-R", ".", "K10", stage + ".v"]


if __name__ == "__main__":
    try:
        sys.exit(k09.main(sys.modules[__name__], "drop the saved PC, or move the deadline on every trap"))
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for the semantic rejections.
