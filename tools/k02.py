"""Run via ./dev trial K0.2 KIND -- python3 -I -B tools/k02.py /path/to/lean [control]."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess

# The K0.1 pin covers the executable. Libraries and bundled Init remain trusted.
LEAN_SHA256 = "9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437"
VERSION = ("Lean (version 4.24.0, arm64-apple-darwin23.6.0, "
           "commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)")
CONTROLS = {
    "omit-mie": ("  | .mie => some .entry", "  | .mie => none"),
    "ignore-lock": ("  s.cfg i = 0", "  (s.cfg i &&& (if i = 15 then 0x7f else 0xff)) = 0"),
    "ignore-fetch": ("  _s.fetch = true", "  True"),
}

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("lean", type=Path)
parser.add_argument("control", nargs="?", choices=CONTROLS)
args = parser.parse_args()
lean = args.lean
if not lean.is_absolute() or not lean.is_file() or not os.access(lean, os.X_OK):
    parser.error("expected an absolute path to the Lean executable")
if hashlib.sha256(lean.read_bytes()).hexdigest() != LEAN_SHA256:
    parser.error("Lean SHA-256 mismatch")

# Start both Lean processes without inherited search paths or toolchain overrides.
version = subprocess.run([lean, "--version"], env={}, stdout=subprocess.PIPE)
if version.returncode or version.stdout != (VERSION + "\n").encode():
    parser.error("unexpected Lean version or failed version check")
print(VERSION, flush=True)

source = Path("proof/k02/Profile.lean")
if args.control:
    if Path(".git").exists():
        parser.error("run mutations in a disposable trial copy")
    before, after = CONTROLS[args.control]
    lines = source.read_bytes().decode("utf-8").split("\n")
    if lines.count(before) != 1:
        parser.error(f"expected exactly one {args.control} line {before!r}")
    index = lines.index(before)
    lines[index] = after
    print(f"{args.control} at {source}:{index + 1} changed {before!r} to {after!r}", flush=True)
    source = Path("Mutation.lean")
    with source.open("xb") as out:
        out.write("\n".join(lines).encode("utf-8"))

os.execve(lean, [lean, "-j1", "-t0", "-DwarningAsError=true", source], {})
