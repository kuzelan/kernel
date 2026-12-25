"""Run from ./dev trial K0.1 KIND -- python3 -I -B tools/k01.py /path/to/lean [control]."""

import argparse
import os
from pathlib import Path
import subprocess

# Lean 4.24.0 darwin_aarch64 release archive, SHA-256
# 17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf
VERSION = ("Lean (version 4.24.0, arm64-apple-darwin23.6.0, "
           "commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)")
CONTROLS = {
    "write-store": "A, Write, Store",
    "read-peer": "A, Read, Data B",
    "execute-data": "A, Execute, Data A",
}

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("lean")
parser.add_argument("control", nargs="?", choices=CONTROLS)
args = parser.parse_args()
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
print(version, flush=True)
if version != VERSION:
    raise SystemExit("Unexpected K0.1 checker")

source = Path("proof/k01/Authority.lean")
if args.control:
    original = source.read_text(encoding="utf-8")
    anchor = "  match r, op, o with\n"
    if original.count(anchor) != 1:
        raise SystemExit("Expected exactly one decision rule block")
    addition = f"  | {CONTROLS[args.control]} => true\n"
    print(f"Adding to allowed after {anchor.strip()!r}: {addition.strip()}", flush=True)
    source = Path("Mutation.lean")
    with source.open("x", encoding="utf-8") as out:
        out.write(original.replace(anchor, anchor + addition))

os.execv(args.lean, [args.lean, "-j1", "-t0", "-DwarningAsError=true", str(source)])
