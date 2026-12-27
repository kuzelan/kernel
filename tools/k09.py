"""Build one K0.9 trial inside a disposable ./dev copy. Use k09_verify.py for audit."""

import argparse
import json
from pathlib import Path
import shutil
import sys
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_pins import SWITCH
from k03_verify import require, sha
import k05
import k06
import k07
import k07_image
import k09_externs as universal
import k09_image

PROOF = Path("build/k09")
ASSEMBLY = Path("proof/k09/window.s")
DENY, ALLOW = "    addi x6, x0, 0x1c\n", "    addi x6, x0, 0x1d\n"
PRIOR = "dc3e54a31100040dcf301eae362c225d47a10d7f1d08ca6acbfc55852644fb5d"
# The control, with the obligations it must break.
CONTROLS = {"permit": ("Denied", "UniversalDenied")}
STAGES = ("image", *universal.PRIOR, *universal.MODULES, "Denied", "Universal", "UniversalCheck",
          "UniversalRequired", "UniversalResumed", "UniversalDenied")
THEOREMS = ("installed_access", "load_outcome", "linked_outcomes", "linked_load", "load_witness")
OBLIGATIONS = ("denied_load_required", "linked_word_denies")
CHECKED = {**k07.CHECKED, "Universal": (*k07.CHECKED["Universal"], *THEOREMS), "Window": THEOREMS,
           **dict.fromkeys(CONTROLS["permit"], OBLIGATIONS)}
del CHECKED["Observed"]  # K0.8's QEMU runs are not repeated
FIELDS = ("pc_before fetch_privilege instbits result_kind pc_after nextpc_after privilege_after x5 x6 x7 x10 x28 "
          "pmpcfg0 pmpaddr0 minstret mip mstatus mcause mepc mtval interrupt retbool writes bus_reads loaded "
          "event_count").split()


def assembly(permit):
    source = ASSEMBLY.read_text()
    require(source.count(DENY) == 1, "expected one permission")
    return source.replace(DENY, ALLOW) if permit else source


def sources(data):
    # The unmodified K0.7 modules import this accepted file for its constants.
    # Only LoadFiles describes the K0.9 images.
    prior = k07_image.rocq_input({name: json.dumps(k07_image.expected_probe("advance", base))
                                  for name, (_, base, _) in k07_image.LINKS.items()})
    require(sha(prior) == PRIOR, "changed K0.7 input")
    result = k07.sources(prior)
    result["LoadFiles"] = data.decode()
    for name in (*universal.MODULES[1:], "Denied"):
        result[name] = Path(f"proof/k09/{name}.v").read_text()
    return result


def predictions(permit, pending, b):
    """Independent literals from the specification, one row per call."""
    t, u, window, known = b + 36, b + 4096, (b + 4096) // 4 + 511, 0x600dda7a
    rights, word = (0x1d, 0x01d00313) if permit else (0x1c, 0x01c00313)
    old = (0x8000000000000007, u, 1)

    # The witness starts minstret at its highest value, so call i ends with i.
    def call(count, pc, priv, bits, after, regs, slot, effects, to=3, status=0x200000000, saves=old, kind=0,
             writes=7, buses=1, value=0):
        return [pc, priv, bits, kind, after, after, to, *regs, *slot, count, 0x80, status, *saves, 0, 0,
                writes, buses, value, effects]

    last = (call(10, u + 4, 0, 0x0082a503, u + 8, (u, rights, window, known, rights), (rights, window), 75, 0,
                 0x200000080, buses=2, value=known) if permit else
            call(9, u + 4, 0, 0x0082a503, t, (u, rights, window, 10, rights), (rights, window), 101,
                 saves=(5, u + 4, u + 8), kind=1, writes=18))
    return [
        call(0, b, 3, 0x00001297, b + 4, (u, 6, 7, 10, 28), (0, 0), 134 if pending else 136),
        call(1, b + 4, 3, 0x0022d293, b + 8, (u // 4, 6, 7, 10, 28), (0, 0), 134),
        call(2, b + 8, 3, 0x1ff28293, b + 12, (window, 6, 7, 10, 28), (0, 0), 134),
        call(3, b + 12, 3, 0x3b029073, b + 16, (window, 6, 7, 10, 28), (0, window), 142),
        call(4, b + 16, 3, word, b + 20, (window, rights, 7, 10, 28), (0, window), 133),
        call(5, b + 20, 3, 0x3a031073, b + 24, (window, rights, 7, 10, 28), (rights, window), 167, writes=14),
        call(6, b + 24, 3, 0x3b0023f3, b + 28, (window, rights, window, 10, 28), (rights, window), 137),
        call(7, b + 28, 3, 0x3a002e73, b + 32, (window, rights, window, 10, rights), (rights, window), 143),
        call(8, b + 32, 3, 0x30200073, u, (window, rights, window, 10, rights), (rights, window), 156, 0,
             0x200000080, writes=13),
        call(9, u, 0, 0x00000297, u + 4, (u, rights, window, 10, rights), (rights, window), 58, 0, 0x200000080),
        last,
    ]


def witnesses(stage, output, permit):
    """K0.9 prints its rows in Window. Universal has K0.5's to K0.7's before them."""
    prior, mark, rest = output.partition("\ntrip_witness\n") if stage == "Universal" else (output, "", output)
    require(mark or stage != "Universal", "Universal: missing K0.7 witness")
    if stage != "Window":
        k07.witnesses(stage, prior, False)
    return k07.observations(rest, permit, FIELDS, predictions) if stage in ("Window", "Universal") else None


def rejection(module, source, code, output):
    """Accept only a loaded word in denied_load_required, the first obligation."""
    k07.rejection(module, source, code, output, "  all: split; [clear; vm_compute; reflexivity |].", 1,
                  '"[]" with "[1611520634]"', OBLIGATIONS[0])


def folder(stage):
    return PROOF if stage in (*universal.MODULES, "Denied") else k07.folder(stage)


def command(stage, cache, lean, root):
    if stage == "image":
        return Path("."), [sys.executable, "-I", "-B", "tools/k09_image.py", lean, cache / k05.ZIG]
    if folder(stage) != PROOF:
        return k07.command(stage, cache, lean, None, root)
    return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv", "-R", root / k05.PROOF, "K05",
                   "-R", root / k06.PROOF, "K06", "-R", root / k07.PROOF, "K07", "-R", ".", "K09", stage + ".v"]


def replay(cache, lean, control, trial):
    import k05_image
    permit = control == "permit"
    print("trial_root", Path.cwd(), flush=True)
    source = assembly(permit)
    if permit:
        ASSEMBLY.write_text(source)
    k03.identify(ASSEMBLY, sha(source.encode()))
    k03.prepare(cache, cache / SWITCH, k05.MODEL)
    for path in (PROOF, k07.COMPARISON, k07.PROOF, k06.PROOF, k05.PROOF, k05.COMBINED):
        path.mkdir()
    _, image = trial.run("image", command("image", cache, lean, Path.cwd())[1])
    artifacts = k09_image.audit_log(image, lean, cache / k05.ZIG)
    require(artifacts.pop("case") == ("allow" if permit else "deny"), "wrong linked permission")
    data = (PROOF / "LoadFiles.v").read_bytes()
    require(data == k05_image.linked_from_log(image), "linked transcription mismatch")
    files = sources(data)
    files.update(universal.generate((k05.MODEL / "rv64d.v").read_bytes(), files))
    for name in ("riscv_extras.vo", "rv64d_types.vo"):
        shutil.copyfile(k05.MODEL / name, k05.COMBINED / name)
        k03.identify(k05.COMBINED / name, k03.digest(k05.MODEL / name))
    for name in STAGES[1:]:
        cwd, argv = command(name, cache, lean, Path.cwd())
        path = cwd / (name + ".v")
        if name not in ("LoadFiles", "Config"):
            with path.open("x") as target:
                target.write(files[name])
        k05.check_source(name, path, files[name])
        reject = name in CONTROLS.get(control, ())
        code, output = trial.run(name, argv, cwd, allow_rejection=reject)
        obj = path.with_suffix(".vo")
        if name in ("Entry", "Trap", "Round", "Window", "Universal"):
            witnesses(name, output, permit)
        if reject:
            require(not obj.exists(), f"{name}: object despite rejection")
            rejection(name, files[name], code, output)
            continue
        k03.identify(obj, k03.CONFIG_VO if name == "Config" else None)
        for theorem in CHECKED.get(name, ()):
            require(k03.checked(output, theorem), f"{name}: missing {theorem}")
    for name, pin in artifacts.items():
        path = (PROOF if name == "LoadFiles.v" else Path("build/k04")) / name
        require(k03.digest(path) == pin, "changed artifact " + name)
    return int(control is not None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--control", choices=CONTROLS, help="let the User load through")
    args = parser.parse_args()
    return k07.limited((args.cache, args.lean), lambda trial: replay(args.cache, args.lean, args.control, trial))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for the semantic rejections.
