"""In a fresh trial copy, build the K0.3 ELF and export its four loaded bytes."""

import argparse
import hashlib
from pathlib import Path
import resource
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from host import ZIG as ZIG_SHA256

B = 0x80000000
OUT = Path("build/k03")


def loaded_bytes(elf):
    # Only this stripped ELF64 layout. No interpreter, dynamic table or relocations.
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    ident = b"\x7fELF\x02\x01\x01" + bytes(9)
    if header != (ident, 2, 243, 1, B, 64, 4120, 0, 64, 56, 1, 64, 3, 2):
        raise ValueError(f"unexpected RV64 executable header {header!r}")
    entry, phoff, shoff = header[4:7]
    segment = struct.unpack_from("<II6Q", elf, phoff)
    if segment != (1, 5, 4096, B, B, 4, 4, 4096):
        raise ValueError(f"expected one four-byte RX PT_LOAD, got {segment!r}")
    offset, address, physical, size = segment[2:6]
    if address % 4 or address + size != 0x80000004 or not 0x80000000 <= address < address + size <= 0x87e00000:
        raise ValueError("invalid PC or extent outside usable K0.2 RAM")

    # Null, executable .text and .shstrtab, with no other sections or data.
    names = b"\0.text\0.shstrtab\0"
    sections = [
        (0,) * 10,
        (1, 1, 6, address, offset, size, 0, 0, 4, 0),
        (7, 3, 0, 0, offset + size, len(names), 0, 0, 1, 0),
    ]
    if len(elf) != shoff + 3 * 64 or list(struct.iter_unpack("<IIQQQQIIQQ", elf[shoff:])) != sections:
        raise ValueError("unexpected file length or section table")
    if any(elf[phoff + 56:offset]) or elf[offset + size:shoff] != names + bytes(3):
        raise ValueError("unexpected padding or section names")

    print(f"entry={entry:#x} phoff={phoff} shoff={shoff} PT_LOAD RX offset={offset} "
          f"vaddr={address:#x} paddr={physical:#x} filesz={size} memsz={segment[6]} align={segment[7]}")
    print(f"ELF and program headers={elf[:phoff + 56].hex(' ')}")
    return elf[offset:offset + size]


def build(zig, mutate):
    if not zig.is_absolute() or not zig.is_file():
        raise ValueError("supply an absolute path to Zig")
    digest = hashlib.sha256()
    with zig.open("rb") as binary:
        for block in iter(lambda: binary.read(1024 * 1024), b""):
            digest.update(block)
    if digest.hexdigest() != ZIG_SHA256:
        raise ValueError("Zig SHA-256 mismatch")
    print(f"zig={zig} sha256={ZIG_SHA256}")

    OUT.mkdir(parents=True)
    source = Path("proof/k03/first.s").read_bytes()
    if mutate:
        if source.count(b"addi x5, x0, 42") != 1:
            raise ValueError("expected exactly one destination to change")
        source = source.replace(b"addi x5, x0, 42", b"addi x6, x0, 42")
    (OUT / "first.s").write_bytes(source)
    print(f"assembly={source!r} sha256={hashlib.sha256(source).hexdigest()}")

    home = OUT.resolve()
    env = dict(PATH="/usr/bin:/bin", HOME=str(home), TMPDIR=str(home),
               ZIG_LOCAL_CACHE_DIR=str(home / "local"), ZIG_GLOBAL_CACHE_DIR=str(home / "global"))
    for cmd in [
        ["-cc1as", "-triple", "riscv64-unknown-elf", "-target-cpu", "generic-rv64",
         "-target-feature", "-c", "-target-feature", "-relax", "-target-abi", "lp64",
         "-filetype", "obj", "-o", "first.o", "first.s"],
        ["ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none",
         "--fatal-warnings", "--strip-all", "-T", "../../proof/k03/first.ld", "-o", "first.elf", "first.o"],
    ]:
        print(f"cwd={OUT} zig {' '.join(cmd)}", flush=True)
        start = time.monotonic()
        subprocess.run([zig, *cmd], cwd=OUT, env=env, stdin=subprocess.DEVNULL, timeout=30, check=True)
        print(f"{cmd[0]} seconds={time.monotonic() - start:.6f}")

    elf = (OUT / "first.elf").read_bytes()
    print(f"first.elf size={len(elf)} sha256={hashlib.sha256(elf).hexdigest()}")
    word = loaded_bytes(elf)
    (OUT / "word.bin").write_bytes(word)
    print(f"word.bin sha256={hashlib.sha256(word).hexdigest()} bytes={word.hex(' ')} decimal={list(word)}")
    # Report agreement separately. Always pass the actual slice to the proof.
    expected = (42 << 20) | ((6 if mutate else 5) << 7) | 0x13
    observed = int.from_bytes(word, "little")
    print(f"artifact observed={observed:#010x} expected={expected:#010x} match={observed == expected}")


if __name__ == "__main__":
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zig", type=Path)
    parser.add_argument("--mutate", action="store_true", help="assemble with destination x6")
    args = parser.parse_args()
    if Path(".git").exists():
        parser.error("run in a disposable trial copy")
    try:
        build(args.zig, args.mutate)
    except (OSError, ValueError, struct.error, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    finally:
        size = sum(p.stat().st_size for p in OUT.rglob("*") if p.is_file())
        print(f"build seconds={time.monotonic() - start:.6f} output_bytes={size} "
              f"self_maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} "
              f"children_maxrss={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}")
