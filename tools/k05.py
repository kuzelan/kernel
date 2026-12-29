"""Build one K0.5 trial inside a disposable ./dev copy. Use k05_verify.py for audit."""

import argparse
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
import host
import k03
from k03_pins import SWITCH
from k03_verify import require
import k05_externs as universal

MODEL = Path("build/model")
PROOF = Path("build/k05")
COMBINED = Path("build/universal")
ZIG = Path("binutils", host.ZIG_FOLDER, "zig")
MPP = "Definition machine_return : bool := false."
STAGES = ("image", *universal.MODULES[:-1], "Universal", "Check", "UniversalCheck")
CONTROLS = ("Check", "UniversalCheck")
FIELDS = ("pc_before instr_info_fetch_privilege fetch_trigger_reentrance instbits pre_dispatch "
          "pc_after privilege_after x5 x6 minstret mcycle mtime mip mstatus post_dispatch "
          "delegatee target retbool event_count").split()


def sources(linked, mutate):
    result = {"Config": Path("proof/k03/Config.v").read_text(), "Linked": linked.decode()}
    for name in universal.MODULES[2:]:
        result[name] = Path(f"proof/k05/{name}.v").read_text()
    entry = result["Entry"]
    require(entry.splitlines().count(MPP) == 1 and entry.count(MPP) == 1, "fixed initial MPP")
    require(re.findall(r"^Eval vm_compute in summary machine_return (\w+)\.$", entry, re.M)
            == ["false", "true"], "fixed pending inputs")
    if mutate:
        result["Entry"] = entry.replace(MPP, MPP.replace("false", "true"))
    return result


def observations(output, mutate):
    """Read both Rocq evaluations. The predictions here are independent literals."""
    evaluations = re.findall(r"^     = \[([\d;\s]+)\]\s*\n     : list Z$", output, re.M)
    require(len(evaluations) == len(re.findall(r"^     = ", output, re.M)) == 2,
            "missing or unexpected witness")
    priv = 3 if mutate else 0
    b, u, t = 0x80000000, 0x80001000, 0x80000004
    results = []
    for pending, row in zip((0, 128), evaluations, strict=True):
        values = [int(w) for w in row.split(";")]
        # Counts include intermediate writes and reads on the two generated paths.
        first = (155 if mutate else 158) - (2 if pending else 0)
        after = [17, 0, 128, 0x200000080, 0, 3, t, 0]
        expected = [
            [b, 3, 1, 0x30200073, 0, u, priv, 5, 6, 0, *after, first],
            [u, priv, int(mutate), 0x02a00293, 0, u + 4, priv, 42, 6, 1, *after, 58 if mutate else 57],
        ]
        require(len(values) == 1 + 2 * len(FIELDS) and values[0] == pending,
                "witness length or incoming mip")
        calls = []
        for index, wanted in enumerate(expected):
            start = 1 + len(FIELDS) * index
            call = dict(zip(FIELDS, values[start:start + len(FIELDS)], strict=True))
            for key, value in zip(FIELDS, wanted, strict=True):
                require(call[key] == value, f"mip {pending} call {index} {key}: {call[key]} != {value}")
            calls.append(call)
        results.append(dict(incoming_mip=pending, calls=calls))
    return results


def rejection(module, source, code, output):
    proof = "  intro p. destruct p; vm_compute; reflexivity."
    lines = source.splitlines()
    require(module in CONTROLS and lines.count(proof) == 1, "missing fixed proof")
    line = lines.index(proof) + 1
    start = proof.index("reflexivity")
    context = "" if module == "Check" else r"\nIn environment\n(?:[^\n]*\n)+?"
    pattern = (rf'File "(?:\./)?{module}\.v", line {line}, characters {start}-{start + 11}:\nError:'
               + context + r'\s*Unable to unify "Some User" with "Some Machine"\.\s*')
    require(code == 1 and output.count("Error:") == 1 and re.fullmatch(pattern, output),
            f"{module}: expected only user_mode_required rejection at line {line}")


def folder(stage):
    if stage == "Config":
        return MODEL
    if stage.startswith("Universal"):
        return COMBINED
    return PROOF


def command(stage, cache, lean, root):
    if stage == "image":
        return Path("."), [sys.executable, "-I", "-B", "tools/k05_image.py", lean, cache / ZIG]
    argv = [cache / SWITCH / "bin/rocq", "c", "-q", "-R"]
    if folder(stage) == PROOF:
        argv.extend([root / MODEL, "Riscv", "-R", ".", "K05"])
    else:
        argv.extend([".", "Riscv"])
    return folder(stage), [*argv, stage + ".v"]


def check_source(name, path, source):
    require(path.read_bytes() == source.encode(), f"{name}: wrong source")
    if name != "Config":  # k03.prepare already reports the pinned Config.v.
        k03.identify(path)


def replay(cache, lean, mutate, trial):
    import k05_image
    print("trial_root", Path.cwd(), flush=True)
    k03.prepare(cache, cache / SWITCH, MODEL)
    PROOF.mkdir()
    _, image = trial.run("image", command("image", cache, lean, Path.cwd())[1])
    artifacts = k05_image.audit_log(image, lean, cache / ZIG)
    linked = (PROOF / "Linked.v").read_bytes()
    require(linked == k05_image.linked_from_log(image), "linked transcription mismatch")
    files = sources(linked, mutate)
    files.update(universal.generate((MODEL / "rv64d.v").read_bytes(), files))
    COMBINED.mkdir()
    for name in ("riscv_extras.vo", "rv64d_types.vo"):
        shutil.copyfile(MODEL / name, COMBINED / name)
        k03.identify(COMBINED / name, k03.digest(MODEL / name))
    for name in STAGES[1:]:
        cwd, argv = command(name, cache, lean, Path.cwd())
        path = cwd / (name + ".v")
        if name not in ("Linked", "Config"):
            with path.open("x") as source:
                source.write(files[name])
        check_source(name, path, files[name])
        reject = mutate and name in CONTROLS
        code, output = trial.run(name, argv, cwd, allow_rejection=reject)
        obj = path.with_suffix(".vo")
        if reject:
            require(not obj.exists(), f"{name}: object despite rejection")
            rejection(name, files[name], code, output)
        else:
            k03.identify(obj, k03.CONFIG_VO if name == "Config" else None)
        if name in ("Entry", "Universal"):
            observations(output, mutate)
            for theorem in ("two_steps", "witness_retired"):
                require(k03.checked(output, theorem), f"{name}: missing {theorem}")
        if name in CONTROLS and not mutate:
            require(k03.checked(output, "user_mode_required"), f"{name}: missing User check")
    for name, pin in artifacts.items():
        path = (PROOF if name == "Linked.v" else Path("build/k04")) / name
        require(k03.digest(path) == pin, "changed artifact " + name)
    return int(mutate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--mutate", action="store_true")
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
        return replay(args.cache, args.lean, args.mutate, trial)
    finally:
        print(f"trial seconds={time.monotonic()-start:.6f} peak_rss_bytes={trial.rss} "
              f"sampled_storage_kib={trial.disk} build_kib={k03.disk_kib(k03.BUILD)}", flush=True)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for both semantic rejections.
