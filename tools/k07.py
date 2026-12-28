"""Build one K0.7 and K0.8 trial inside a disposable ./dev copy. Use k07_verify.py for audit."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_pins import SWITCH
from k03_verify import require, sha
import k05
import k06
import k06_image
import k07_externs as universal
import k08_observe

PROOF = Path("build/k07")
COMPARISON = Path("build/k08")
ASSEMBLY = Path("proof/k07/trip.s")
ADVANCE, REPEAT = "    addi x10, x10, 4\n", "    addi x10, x10, 0\n"
PRIOR = "3e50191844ede0ef17cc5b1db6478ba7a3db0f9603909c06ba893b564d17e8c1"
UNIVERSAL = ("Universal", "UniversalCheck", "UniversalRequired", "UniversalResumed")
STAGES = ("image", "observe", *universal.PRIOR, *universal.MODULES, "Traces", "Resumed", "Observed", *UNIVERSAL)
# Each control, with the obligations it must break and the stages it leaves out.
CONTROLS = {"repeat": ("Resumed", "UniversalResumed"), "exchange": ("Observed",)}
OMITTED = {"repeat": ("observe", "Traces", "Observed"), "exchange": UNIVERSAL}
THEOREMS = ("saved_pc_returns", "round_trip", "resumed_instruction", "agrees_with_k06", "linked_trips", "trip_witness")
OBLIGATIONS = ("resumed_pc_required", "linked_word_advances")
COMPARED = ("observed_program", "observed_call_required", "observed_states_certified", "observed_challenges",
            "recorded_runs_certified")
CHECKED = {**k06.CHECKED, "Universal": (*k06.THEOREMS, *THEOREMS, "certified_call"), "Round": THEOREMS,
           "Certified": ("certified_call",), "Observed": COMPARED,
           **dict.fromkeys(CONTROLS["repeat"], OBLIGATIONS)}
FIELDS = ("pc_before fetch_privilege fetch_trigger_reentrance instbits result_kind pre_dispatch pc_after "
          "nextpc_after privilege_after x5 x6 x10 x11 minstret mcycle mtime mip mstatus mcause mepc mtval "
          "mscratch post_dispatch retbool event_count").split()


def stages(control):
    return tuple(name for name in STAGES if name not in OMITTED.get(control, ()))


def assembly(repeat):
    source = ASSEMBLY.read_text()
    require(source.count(ADVANCE) == 1, "expected one advance")
    return source.replace(ADVANCE, REPEAT) if repeat else source


def sources(data, traces=None):
    # The unmodified K0.6 modules import this accepted file for its constants.
    # Only Files describes the K0.7 images, and only Traces the QEMU runs.
    prior = k06_image.rocq_input(json.dumps(k06_image.expected_probe("ecall")))
    require(sha(prior) == PRIOR, "changed K0.6 input")
    result = k06.sources(prior)
    result["Files"] = data.decode()
    for name in ("Steps", "Round"):
        result[name] = Path(f"proof/k07/{name}.v").read_text()
    for name in ("Decode", "Certified"):
        result[name] = Path(f"proof/k08/{name}.v").read_text()
    result["Resumed"] = Path("proof/k07/Resumed.v").read_text()
    if traces:
        result.update(Traces=traces, Observed=Path("proof/k08/Observed.v").read_text())
    return result


def predictions(repeat, pending, b):
    """Independent literals from the specification, one row per call."""
    t, u = b + 4, b + 4096
    ready, trapped = 0x200000080, 0x200000000
    old, back = 0x8000000000000007, u + 4 if repeat else u + 8

    def call(pc, priv, word, after, to, regs, count, status, saves, effects, kind=0):
        return [pc, priv, int(priv == 3), word, kind, 0, after, after, to, regs[0], 6, *regs[1:], count,
                17, 0, 0x80, status, *saves, 0, 0, 0, effects]

    saved, moved = (8, u + 4, 0), (8, back, 0)
    last = (call(u + 4, 0, 0x73, t, 3, (42, 291, 11), 6, trapped, saved, 87, kind=1) if repeat else
            call(u + 8, 0, 0x597, u + 12, 0, (42, 291, u + 8), 7, ready, moved, 58))
    return [
        call(b, 3, 0x30200073, u, 0, (5, 10, 11), 0, ready, (old, u, 1), 156 if pending else 158),
        call(u, 0, 0x02a00293, u + 4, 0, (42, 10, 11), 1, ready, (old, u, 1), 57),
        call(u + 4, 0, 0x73, t, 3, (42, 10, 11), 1, trapped, saved, 87, kind=1),
        call(t, 3, 0x34102573, t + 4, 3, (42, u + 4, 11), 2, trapped, saved, 136),
        call(t + 4, 3, 0x00050513 if repeat else 0x00450513, t + 8, 3, (42, back, 11), 3, trapped, saved, 134),
        call(t + 8, 3, 0x34151073, t + 12, 3, (42, back, 11), 4, trapped, moved, 136),
        call(t + 12, 3, 0x12300513, t + 16, 3, (42, 291, 11), 5, trapped, moved, 133),
        call(t + 16, 3, 0x30200073, back, 0, (42, 291, 11), 6, ready, moved, 156),
        last,
    ]


def observations(output, case, fields=FIELDS, predict=predictions):
    """Read both Rocq evaluations and compare every field of every call at both bases."""
    pattern = r"^     = \[(\[[\d;\s]+\];\s+\[[\d;\s]+\])\]\s*\n     : list \(list Z\)$"
    evaluations = re.findall(pattern, output, re.M)
    require(len(evaluations) == len(re.findall(r"^     = ", output, re.M)) == 2,
            "missing or unexpected witness")
    width, results = len(fields), []
    for pending, text in zip((0, 128), evaluations, strict=True):
        for base, row in zip((0x80000000, 0x87dfe000), re.findall(r"\[([^\]]+)\]", text), strict=True):
            values = [int(w) for w in row.split(";")]
            rows = predict(case, pending, base)
            require(len(values) == 2 + len(rows) * width and values[:2] == [base, pending],
                    "witness length, base or incoming mip")
            calls = []
            for index, wanted in enumerate(rows):
                start = 2 + width * index
                call = dict(zip(fields, values[start:start + width], strict=True))
                for key, value in zip(fields, wanted, strict=True):
                    require(call[key] == value,
                            f"base {base:#x} mip {pending} call {index} {key}: {call[key]} != {value}")
                calls.append(call)
            results.append(dict(base=base, incoming_mip=pending, calls=calls))
    return results


def witnesses(stage, output, repeat):
    """K0.5 prints its rows in Entry, K0.6 in Trap, K0.7 in Round. Universal has all three, in that order."""
    if stage == "Round":
        return observations(output, repeat)
    if stage != "Universal":
        return k06.witnesses(stage, output, False)
    prior, mark, rest = output.partition("\ntrap_witness\n")
    require(mark, "Universal: missing K0.6 witness")
    k06.witnesses(stage, prior, False)
    return observations(rest, repeat)


def rejection(module, source, code, output, proof="  all: clear; vm_compute; reflexivity.", count=2,
              difference='"4104" with "4100"', theorem="resumed_pc_required"):
    """Accept only the given mismatch in one obligation, here the PC."""
    lines = source.splitlines()
    require(lines.count(proof) == count, "missing fixed proofs")
    first = next(n for n, line in enumerate(lines) if line.startswith(f"Theorem {theorem} "))
    line = lines.index(proof, first) + 1
    start = proof.index("reflexivity")
    # The fixed proof clears its context, so neither message lists an environment.
    pattern = (rf'File "(?:\./)?{module}\.v", line {line}, characters {start}-{start + 11}: '
               rf'Error: Unable to unify {re.escape(difference)}\.')
    require(code == 1 and re.fullmatch(pattern, " ".join(output.split())),
            f"{module}: expected only {theorem} rejection at line {line}")


def verdicts(output, exchanged):
    """The decoder's verdict and first difference for both runs, as Rocq prints them."""
    calls, differences = [], []
    for b in (0x80000000, 0x87dfe000):
        call, trap = b + 4100, b + 4
        calls.append(f"Mismatch PreTrapPC {call} {trap}" if exchanged else f"OneCall {call} 291 {call + 4}")
        differences.append(f"Some (2%nat, 0%nat, Some {call}, Some {trap})" if exchanged else "None")
    printed = (f"= [{'; '.join(calls)}] : list Verdict = [{'; '.join(differences)}] "
               ": list (option (nat * nat * option Z * option Z)) ")
    text = " ".join(output.split()) + " "
    require(text.startswith(printed), f"Observed: unexpected verdicts {text[:200]}")
    return dict(calls=calls, differences=differences), text[len(printed):]


def mismatch(source, code, output):
    """Accept only the exchanged PCs in observed_call_required, after observed_program has passed."""
    wanted, rest = verdicts(output, True)
    expected = "; ".join(f"OneCall {b + 4100} 291 {b + 4104}" for b in (0x80000000, 0x87dfe000))
    proof = "  vm_compute. reflexivity."
    lines = [n for n, line in enumerate(source.splitlines(), 1) if line == proof]
    require(len(lines) == 4, "missing fixed proofs")
    message = (f'File "./Observed.v", line {lines[1]}, characters 14-25: Error: Unable to unify '
               f'"[{expected}]" with "[{"; ".join(wanted["calls"])}]". ')
    require(code == 1 and rest == message, f"Observed: expected only observed_call_required rejection: {rest[:200]}")


def folder(stage):
    if stage in ("Decode", "Certified", "Traces", "Observed"):
        return COMPARISON
    return PROOF if stage in ("Files", "Steps", "Round", "Resumed") else k06.folder(stage)


def command(stage, cache, lean, qemu, root):
    zig = cache / k05.ZIG
    if stage == "image":
        return Path("."), [sys.executable, "-I", "-B", "tools/k07_image.py", lean, zig]
    if stage == "observe":
        return Path("."), [sys.executable, "-I", "-B", "tools/k08_observe.py", qemu, zig]
    if folder(stage) not in (PROOF, COMPARISON):
        return k06.command(stage, cache, lean, root)
    argv = [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv", "-R", root / k05.PROOF, "K05",
            "-R", root / k06.PROOF, "K06"]
    if folder(stage) == COMPARISON:
        argv += ["-R", root / PROOF, "K07", "-R", ".", "K08"]
    else:
        argv += ["-R", ".", "K07"]
    return folder(stage), [*argv, stage + ".v"]


def replay(cache, lean, qemu, control, trial):
    import k05_image
    import k07_image
    print("trial_root", Path.cwd(), flush=True)
    repeat = control == "repeat"
    source = assembly(repeat)
    if repeat:
        ASSEMBLY.write_text(source)
    k03.identify(ASSEMBLY, sha(source.encode()))
    k03.prepare(cache, cache / SWITCH, k05.MODEL)
    for path in (COMPARISON, PROOF, k06.PROOF, k05.PROOF, k05.COMBINED):
        path.mkdir()
    _, image = trial.run("image", command("image", cache, lean, qemu, Path.cwd())[1])
    artifacts = k07_image.audit_log(image, lean, cache / k05.ZIG)
    require(artifacts.pop("case") == ("repeat" if repeat else "advance"), "wrong linked instruction")
    data = (PROOF / "Files.v").read_bytes()
    require(data == k05_image.linked_from_log(image), "linked transcription mismatch")
    traces = None
    if not repeat:
        _, output = trial.run("observe", command("observe", cache, lean, qemu, Path.cwd())[1])
        runs = k08_observe.audit_log(output, qemu, artifacts)
        traces = k08_observe.traces_source(runs)
        require(k08_observe.TRACES.read_text() == traces, "recorded transcription mismatch")
        if control == "exchange":
            traces = k08_observe.traces_source({name: k08_observe.exchange(run) for name, run in runs.items()})
            k08_observe.TRACES.write_text(traces)
    files = sources(data, traces)
    if control != "exchange":
        files.update(universal.generate((k05.MODEL / "rv64d.v").read_bytes(), sources(data)))
    for name in ("riscv_extras.vo", "rv64d_types.vo"):
        shutil.copyfile(k05.MODEL / name, k05.COMBINED / name)
        k03.identify(k05.COMBINED / name, k03.digest(k05.MODEL / name))
    for name in stages(control):
        if name in ("image", "observe"):
            continue
        cwd, argv = command(name, cache, lean, qemu, Path.cwd())
        path = cwd / (name + ".v")
        if name not in ("Files", "Traces", "Config"):
            with path.open("x") as target:
                target.write(files[name])
        k05.check_source(name, path, files[name])
        reject = name in CONTROLS.get(control, ())
        code, output = trial.run(name, argv, cwd, allow_rejection=reject)
        obj = path.with_suffix(".vo")
        if name in ("Entry", "Trap", "Round", "Universal"):
            witnesses(name, output, repeat)
        if name == "Observed":
            verdicts(output, reject)
        if reject:
            require(not obj.exists(), f"{name}: object despite rejection")
            mismatch(files[name], code, output) if name == "Observed" else rejection(name, files[name], code, output)
            continue
        k03.identify(obj, k03.CONFIG_VO if name == "Config" else None)
        for theorem in CHECKED.get(name, ()):
            require(k03.checked(output, theorem), f"{name}: missing {theorem}")
    for name, pin in artifacts.items():
        path = (PROOF if name == "Files.v" else Path("build/k04")) / name
        require(k03.digest(path) == pin, "changed artifact " + name)
    return int(control is not None)


def limited(tools, body):
    """Run body on a trial in this disposable copy, within the time limit, and report what it used."""
    require(not Path(".git").exists() and Path.cwd().name.startswith("kuzelan-trial-")
            and all(tool.is_absolute() for tool in tools), "expected disposable copy and absolute pins")
    os.umask(0o077)
    start = time.monotonic()
    for sig in (signal.SIGALRM, signal.SIGTERM):
        signal.signal(sig, k03.interrupted)
    signal.alarm(1800)
    k03.BUILD.mkdir()
    trial = k03.Trial(tools[0])
    try:
        return body(trial)
    finally:
        print(f"trial seconds={time.monotonic()-start:.6f} peak_rss_bytes={trial.rss} "
              f"sampled_storage_kib={trial.disk} build_kib={k03.disk_kib(k03.BUILD)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("qemu", type=Path)
    parser.add_argument("--control", choices=CONTROLS,
                        help="omit the advance of the saved PC, or exchange the recorded PCs around the trap")
    args = parser.parse_args()
    return limited((args.cache, args.lean, args.qemu),
                   lambda trial: replay(args.cache, args.lean, args.qemu, args.control, trial))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for the semantic rejections.
