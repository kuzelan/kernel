"""K0.4. In a trial run with LEAN ZIG [--move]. For a query use LEAN --extract FILE [--address N]..."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import tempfile
import time

LEAN = "9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437"
ZIG = "b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593"
FIRST = "4035bc3e702b033c9c35d918313252a72d81591c3abe839d55ece11474d72126"
SRC = Path("proof/k04")
OUT = Path("build/k04")
OPTIONS = ["-j1", "-t0", "-DwarningAsError=true"]


def pin(path, expected):
    if not path.is_absolute() or not path.is_file():
        raise ValueError("supply absolute tool paths")
    with path.open("rb") as binary:
        if hashlib.file_digest(binary, "sha256").hexdigest() != expected:
            raise ValueError(f"wrong executable digest for {path}")


def environment(directory):
    home = directory.resolve()
    return dict(PATH="/usr/bin:/bin", HOME=str(home), TMPDIR=str(home),
                ZIG_LOCAL_CACHE_DIR=str(home / "local"), ZIG_GLOBAL_CACHE_DIR=str(home / "global"))


def program():
    return (SRC / "Image.lean").read_bytes() + b"\n" + (SRC / "Main.lean").read_bytes()


def query(args):
    if not args.extract.is_file() or any(n < 0 for n in args.address):
        raise ValueError("expected a regular file and natural addresses")
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "Query.lean"
        source.write_bytes(program())
        result = subprocess.run(
            [args.lean, *OPTIONS, "--run", source, args.extract.resolve(), *map(str, args.address)],
            env=environment(Path(tmp)), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
            text=True, timeout=120)
        if result.returncode:
            raise ValueError(result.stdout)
        line = result.stdout.splitlines()[-1]  # skip Image.lean's axiom reports
        value = json.loads(line)
        print(line)
        return int(value is None)


def artifact(name):
    data = (OUT / name).read_bytes()
    print("artifact", name, len(data), hashlib.sha256(data).hexdigest())
    return data


def stage(name, command, deadline):
    print("command", name, *command, flush=True)
    start = time.monotonic()
    run = subprocess.run(command, cwd=OUT, env=environment(OUT), stdin=subprocess.DEVNULL,
                         timeout=deadline-start, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    print("stage", name, run.returncode, f"{time.monotonic()-start:.6f}")
    if name != "check":
        run.check_returncode()
    return run


def link(zig, name, step, deadline):
    (OUT / f"{name}.s").write_bytes(Path(f"proof/{step}/{name}.s").read_bytes())
    stage(f"{name}-assemble", [
        zig, "-cc1as", "-triple", "riscv64-unknown-elf", "-target-cpu", "generic-rv64",
        "-target-feature", "-c", "-target-feature", "-relax", "-target-abi", "lp64",
        "-filetype", "obj", "-o", f"{name}.o", f"{name}.s"], deadline)
    artifact(f"{name}.o")
    stage(f"{name}-link", [
        zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none",
        "--fatal-warnings", "--strip-all", "-T", f"../../proof/{step}/{name}.ld",
        "-o", f"{name}.elf", f"{name}.o"], deadline)
    return artifact(f"{name}.elf")


def bind(name, data):
    print("disk", name, data.hex())
    words = [hex(int.from_bytes(data[p:p+128], "little")) for p in range(0, len(data), 128)]
    return f"def {name} : File := unpack {len(data)} [{', '.join(words)}]\n"


def trial(args, deadline):
    pin(args.zig, ZIG)
    OUT.mkdir(parents=True)
    first = link(args.zig, "first", "k03", deadline)
    if len(first) != 4312 or hashlib.sha256(first).hexdigest() != FIRST:
        raise ValueError("K0.3 ELF changed")
    multi = link(args.zig, "multi", "k04", deadline)
    subject = bytearray(multi)
    if args.move:
        for p in (136, 144):  # second p_vaddr and p_paddr only
            if int.from_bytes(multi[p:p+8], "little") != 0x80002000:
                raise ValueError("unexpected original destination")
            subject[p:p+8] = (0x80003000).to_bytes(8, "little")
    (OUT / "subject.elf").write_bytes(subject)
    current = artifact("subject.elf")
    changes = [p for p, (a, b) in enumerate(zip(multi, current, strict=True)) if a != b]
    if current != subject or changes != ([137, 145] if args.move else []):
        raise ValueError(f"unexpected byte differences {changes}")
    print("changes", changes)

    binding = bind("first", first) + bind("multi", multi) + bind("subject", current)
    binding += f"def shifted : Bool := {str(args.move).lower()}\n"
    print("binding", json.dumps(binding))
    fixture = (SRC / "Fixtures.lean").read_bytes()
    if fixture.count(b"-- INPUTS\n") != 1:
        raise ValueError("expected exactly one input block")
    source = program() + b"\n" + fixture.replace(b"-- INPUTS\n", binding.encode())
    if not args.move:
        source += b"\n#print axioms K04.Fixtures.original_layout\n"
    (OUT / "Checked.lean").write_bytes(source)
    if artifact("Checked.lean") != source:
        raise ValueError("checker write mismatch")
    check = stage("check", [args.lean, *OPTIONS, "Checked.lean"], deadline)
    if not args.move:
        check.check_returncode()
        return 0
    line = source[:source.index(b"theorem original_layout ")].count(b"\n") + 1
    diagnostic = (f"Checked.lean:{line}:80: error: Tactic `decide` proved that the proposition\n"
                  "  atAddress subject D = some { value := 17, flags := 6, source := some 8192 }\n"
                  "is false\n")
    if (check.returncode != 1 or check.stdout.count("error:") != 1
            or not check.stdout.endswith(diagnostic)):
        raise ValueError("expected only the false original_layout assertion")
    print("rejected K04.Fixtures.original_layout")
    return 1


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("zig", type=Path, nargs="?")
    parser.add_argument("--move", action="store_true")
    parser.add_argument("--extract", type=Path)
    parser.add_argument("--address", type=lambda s: int(s, 0), action="append", default=[])
    args = parser.parse_args()
    if (platform.system(), platform.machine(), sys.version_info[:3]) != ("Darwin", "arm64", (3, 15, 2)):
        parser.error("requires ARM64 macOS and Python 3.15.2")
    pin(args.lean, LEAN)
    if args.extract:
        if args.zig or args.move:
            parser.error("queries take no Zig or mutation")
        return query(args)
    if not args.zig or args.address or Path(".git").exists() or OUT.exists():
        parser.error("run LEAN ZIG [--move] in a fresh trial")
    try:
        status = trial(args, start+120)
    finally:
        metrics = dict(seconds=time.monotonic()-start,
                       self_maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                       children_maxrss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                       output_bytes=sum(p.stat().st_size for p in OUT.rglob("*") if p.is_file()))
        print("metrics", json.dumps(metrics))
    if (not 0 < metrics["seconds"] <= 120 or not 0 < metrics["output_bytes"] <= 2**30
            or not 0 < metrics["self_maxrss"] <= 2**32 or not 0 < metrics["children_maxrss"] <= 2**32):
        raise ValueError("trial measurement missing or outside limits")
    return status


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"K0.4 error: {exc}", file=sys.stderr)
        raise SystemExit(2)
