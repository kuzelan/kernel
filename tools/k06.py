"""Build one K0.6 trial inside a disposable ./dev copy. Use k06_verify.py for audit."""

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
import k05_externs
import k05_image
import k06_externs as universal

PROOF = Path("build/k06")
ASSEMBLY = Path("proof/k06/trap.s")
ECALL, ILLEGAL = "    ecall\n", "    csrrw x0, 0xc00, x0\n"
PRIOR = "1f81d7b206ad17f28f9e762b7e71d94736e335c73800a6c8eab4c220bf78b0ba"
CONTROLS = ("Required", "UniversalRequired")
STAGES = ("image", *k05_externs.MODULES, *universal.MODULES, "Universal", "UniversalCheck", *CONTROLS)
THEOREMS = ("saved_values", "through_entry", "through_handler", "linked_image", "trap_witness")
OBLIGATIONS = ("ecall_cause_required", "linked_word_is_ecall")
PRIOR_CHECK = dict.fromkeys(("Check", "UniversalCheck"), ("user_mode_required",))  # K0.5's own
CHECKED = {"Trap": THEOREMS, "Universal": THEOREMS, **PRIOR_CHECK, **dict.fromkeys(CONTROLS, OBLIGATIONS)}
FIELDS = ("pc_before fetch_privilege fetch_trigger_reentrance instbits result_kind pre_dispatch pc_after "
          "nextpc_after privilege_after x5 x6 minstret mcycle mtime mip mstatus mcause mepc mtval mscratch "
          "post_dispatch retbool event_count").split()


def assembly(illegal):
    source = ASSEMBLY.read_text()
    require(source.count(ECALL) == 1, "expected one ECALL")
    return source.replace(ECALL, ILLEGAL) if illegal else source


def sources(data):
    # The unmodified K0.5 modules import this accepted file for its constants.
    # Only Bytes describes the K0.6 image.
    linked = k05_image.rocq_input(json.dumps(k05_image.expected_probe()))
    require(sha(linked) == PRIOR, "changed K0.5 input")
    result = k05.sources(linked, False)
    result["Bytes"] = data.decode()
    for name in (*universal.MODULES[1:], "Required"):
        result[name] = Path(f"proof/k06/{name}.v").read_text()
    return result


def predictions(illegal, pending):
    """Independent literals from the specification, one row per call."""
    b, t, u = 0x80000000, 0x80000004, 0x80001000
    old = [0x200000080, 0x8000000000000007, u, 1]
    word, kind, cause, value = (0xc0001073, 2, 2, 0xc0001073) if illegal else (0x73, 1, 8, 0)
    saved = [0x200000000, cause, u + 4, value]
    clock = [17, 0, 0x80]
    return [
        [b, 3, 1, 0x30200073, 0, 0, u, u, 0, 5, 6, 0, *clock, *old, 0, 0, 0, 156 if pending else 158],
        [u, 0, 0, 0x02a00293, 0, 0, u + 4, u + 4, 0, 42, 6, 1, *clock, *old, 0, 0, 0, 57],
        [u + 4, 0, 0, word, kind, 0, t, t, 3, 42, 6, 1, *clock, *saved, 0, 0, 0, 87],
        [t, 3, 1, 0x34029073, 0, 0, t + 4, t + 4, 3, 42, 6, 2, *clock, *saved, 42, 0, 0, 137],
    ]


def observations(output, illegal):
    """Read both Rocq evaluations and compare every field."""
    evaluations = re.findall(r"^     = \[([\d;\s]+)\]\s*\n     : list Z$", output, re.M)
    require(len(evaluations) == len(re.findall(r"^     = ", output, re.M)) == 2,
            "missing or unexpected witness")
    width, results = len(FIELDS), []
    for pending, row in zip((0, 128), evaluations, strict=True):
        values = [int(w) for w in row.split(";")]
        require(len(values) == 1 + 4 * width and values[0] == pending, "witness length or incoming mip")
        calls = []
        for index, wanted in enumerate(predictions(illegal, pending)):
            start = 1 + width * index
            call = dict(zip(FIELDS, values[start:start + width], strict=True))
            for key, value in zip(FIELDS, wanted, strict=True):
                require(call[key] == value, f"mip {pending} call {index} {key}: {call[key]} != {value}")
            calls.append(call)
        results.append(dict(incoming_mip=pending, calls=calls))
    return results


def witnesses(stage, output, illegal):
    """K0.5 prints its rows in Entry, K0.6 in Trap. Universal has both, in that order."""
    prior, mark, rest = output.partition("\nwitness_retired\n") if stage == "Universal" else (output, "", output)
    require(mark or stage != "Universal", "Universal: missing K0.5 witness")
    if stage != "Trap":
        k05.observations(prior, False)
    return observations(rest, illegal) if stage != "Entry" else None


def rejection(module, source, code, output):
    """Accept only the cause mismatch in ecall_cause_required, the first obligation."""
    proof = "  vm_compute. reflexivity."
    lines = source.splitlines()
    require(module in CONTROLS and lines.count(proof) == 2, "missing fixed proofs")
    line = lines.index(proof) + 1
    start = proof.index("reflexivity")
    # The fixed proof clears its context, so neither message lists an environment.
    pattern = (rf'File "(?:\./)?{module}\.v", line {line}, characters {start}-{start + 11}:\n'
               r'Error:\s+Unable to unify "8" with "2"\.\s*')
    require(code == 1 and output.count("Error:") == 1 and re.fullmatch(pattern, output),
            f"{module}: expected only ecall_cause_required rejection at line {line}")


def folder(stage):
    return PROOF if stage in (*universal.MODULES, "Required") else k05.folder(stage)


def command(stage, cache, lean, root):
    if stage == "image":
        return Path("."), [sys.executable, "-I", "-B", "tools/k06_image.py", lean, cache / k05.ZIG]
    if folder(stage) != PROOF:
        return k05.command(stage, cache, lean, root)
    return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv",
                   "-R", root / k05.PROOF, "K05", "-R", ".", "K06", stage + ".v"]


def replay(cache, lean, illegal, trial):
    import k06_image
    print("trial_root", Path.cwd(), flush=True)
    source = assembly(illegal)
    if illegal:
        ASSEMBLY.write_text(source)
    k03.identify(ASSEMBLY, sha(source.encode()))
    k03.prepare(cache, cache / SWITCH, k05.MODEL)
    for path in (PROOF, k05.PROOF, k05.COMBINED):
        path.mkdir()
    _, image = trial.run("image", command("image", cache, lean, Path.cwd())[1])
    artifacts = k06_image.audit_log(image, lean, cache / k05.ZIG)
    require(artifacts.pop("case") == ("illegal" if illegal else "ecall"), "wrong linked instruction")
    data = (PROOF / "Bytes.v").read_bytes()
    require(data == k05_image.linked_from_log(image), "linked transcription mismatch")
    files = sources(data)
    files.update(universal.generate((k05.MODEL / "rv64d.v").read_bytes(), files))
    for name in ("riscv_extras.vo", "rv64d_types.vo"):
        shutil.copyfile(k05.MODEL / name, k05.COMBINED / name)
        k03.identify(k05.COMBINED / name, k03.digest(k05.MODEL / name))
    for name in STAGES[1:]:
        cwd, argv = command(name, cache, lean, Path.cwd())
        path = cwd / (name + ".v")
        if name not in ("Bytes", "Config"):
            with path.open("x") as target:
                target.write(files[name])
        k05.check_source(name, path, files[name])
        reject = illegal and name in CONTROLS
        code, output = trial.run(name, argv, cwd, allow_rejection=reject)
        obj = path.with_suffix(".vo")
        if name in ("Entry", "Trap", "Universal"):
            witnesses(name, output, illegal)
        if reject:
            require(not obj.exists(), f"{name}: object despite rejection")
            rejection(name, files[name], code, output)
            continue
        k03.identify(obj, k03.CONFIG_VO if name == "Config" else None)
        for theorem in CHECKED.get(name, ()):
            require(k03.checked(output, theorem), f"{name}: missing {theorem}")
    for name, pin in artifacts.items():
        path = (PROOF if name == "Bytes.v" else Path("build/k04")) / name
        require(k03.digest(path) == pin, "changed artifact " + name)
    return int(illegal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--illegal", action="store_true")
    args = parser.parse_args()
    require(not Path(".git").exists() and Path.cwd().name.startswith("kuzelan-trial-")
            and args.cache.is_absolute() and args.lean.is_absolute(), "expected disposable copy and absolute pins")
    os.umask(0o077)
    start = time.monotonic()
    for sig in (signal.SIGALRM, signal.SIGTERM):
        signal.signal(sig, k03.interrupted)
    signal.alarm(1800)
    k03.BUILD.mkdir()
    trial = k03.Trial(args.cache)
    try:
        return replay(args.cache, args.lean, args.illegal, trial)
    finally:
        print(f"trial seconds={time.monotonic()-start:.6f} peak_rss_bytes={trial.rss} "
              f"sampled_storage_kib={trial.disk} build_kib={k03.disk_kib(k03.BUILD)}", flush=True)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for both semantic rejections.
