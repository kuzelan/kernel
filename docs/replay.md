# Replay the proofs on your machine

[README](../README.md) · [Proof rules](proofs.md) · [Harness](harness.md) · [Reference tools](k03-tools.md)

These instructions cover K0.1 to K0.12, K1.1 to K1.12 and K2.1 to K2.3 on ARM64 macOS or x86-64 Linux.
Everything comes from public sources. Use a clean checkout of this repository and run all commands from its root.

## Install these first

| System | Packages |
| --- | --- |
| ARM64 macOS | The Xcode command line tools, and `gmp`, `opam`, `pkgconf`, `python` and `z3` from Homebrew |
| x86-64 Linux, with the names of Debian and Ubuntu | `bubblewrap`, `build-essential`, `curl`, `git`, `libgmp-dev`, `opam`, `pkg-config`, `procps`, `python3`, `rsync`, `unzip`, `xz-utils` and `z3` |

Python has to be 3.12 or later and opam 2.1 or later. Allow 10 GB of disk space and 8 GB of memory.

## Build the tools

Give the setup a new folder outside the checkout. Its path must have no spaces or quotes.

```sh
tools="$HOME/kuzelan-tools"
python3 -I -B tools/replay_setup.py "$tools"
```

The [setup](../tools/replay_setup.py) downloads Lean 4.24.0 and Zig 0.14.1 as released. It builds OCaml, Sail 0.20.3 and Rocq 9.1.1 from their sources, generates the Rocq text of the RISC-V model with Sail and compiles it. This runs the build scripts of about 60 packages with your permissions. Apart from temporary files it writes only to the new folder, and it leaves other installations of these tools alone. If it stops, fix the cause, remove the folder and start again.

## Check the proofs

```sh
lean="$tools/lean/bin/lean"
zig=$(echo "$tools"/cache/binutils/*/zig)
mkdir "$tools/proofs"
./dev trial K0.11 replay -- python3 -I -B tools/k11.py "$tools/cache" "$lean"
./dev trial K0.3 replay -- python3 -I -B tools/k03.py "$tools/cache" --universal
./dev trial K0.4 replay -- python3 -I -B tools/k04.py "$lean" "$zig"
for n in 5 6 7; do
  ./dev trial K0.$n replay -- sh -c "mkdir -p build/k0$n && python3 -I -B tools/k0${n}_image.py '$lean' '$zig'"
done
./dev trial K2.3 replay -- python3 -I -B tools/proofs.py "$tools/cache" "$lean" "$tools/proofs"
```

Each trial has to print `Process exit 0`. The first one checks the Lean proofs of K0.1, K0.2 and K0.11.
The loop checks what Lean proves about the linked programs of K0.5 to K0.7. The last trial checks the Rocq
proofs of K0.5 to K0.12 and K1. In K2 it checks the [manifest encoder and parser](k2-manifest.md)
and the [host check](k2-check.md). The example
below is from the [empty store run at K1.12](../evidence/K1.12.md#results), before the K2 files were added.

```text
0 loaded, 98 compiled: Shared Handoff Sample Facts Instances Config ...
863 assumption reports as expected in 991 s, peak RSS 1342668800 bytes, storage 2080956 KiB
```

`./dev trial` works in a temporary copy and prints the folder with the log. It keeps compiled proofs in `$tools/proofs`, so a second run with the same Python [loads them](harness.md#reuse-compiled-proofs).

Then see a wrong claim fail. This control removes the instruction LD from the table that K0.12 uses, so the table no longer covers every load. The command has to exit with status 1, after `Error: Unable to unify "[]" with "[12291]"`. The number is `0x3003`, an LD instruction that the table now lacks.

```sh
./dev trial K0.12 mutation -- python3 -I -B tools/proofs.py "$tools/cache" "$lean" "$tools/proofs" --control width
```

## What this shows

* **Lean and Rocq accept the proofs on your machine.** The commands also compare the linked files, and from K0.5 on what each machine proof assumes and the examples it computes, with fixed expectations. For K0.3 they compare the assumptions of the main theorems, and check that the others assume nothing except functions that the model leaves undefined. The [records](../evidence/) state what the proofs mean and what they leave open.
* **The inputs are the same as in the records.** The proof sources come from your checkout. The digests of the released programs, the text of the generated model and the linked files are fixed in the scripts. The sources of the tools are fixed by commit or checksum. Python, Z3, opam and the compiler come from your system and are not fixed.
* **What you build has digests of its own,** because it contains paths and differs between systems. The setup records those of Rocq, its libraries and the compiled model in `cache/built.json`. Later runs stop if one of them no longer matches. The other built programs, such as Sail, only help to produce these files and the fixed text of the model.
* **You still trust** the tools, their sources, your compiler and your machine. A replay shows nothing about real processors.

The comparison with QEMU in K0.8 is a test on the maintainer’s machine. The [recheck in one file](harness.md#recheck-in-one-file), the controls of K0.1, K0.2 and K0.5 to K0.10 and the verifiers that audit whole runs also remain there. A replay elsewhere confirms a result, but a [checkpoint](harness.md#checkpoints) still needs its run with the reference tools.

With those tools, run `python3 -I -B` followed by the command for the checkpoint.

* [`tools/k12_verify.py CACHE LEAN`](../tools/k12_verify.py) replays K0.11 and K0.12 as they were.
* [`tools/k2_verify.py CACHE LEAN STORE`](../tools/k2_verify.py) checks the direct Rocq proofs from K0.5 through K2.3 with `--fresh`. It runs all K2 controls and selected earlier controls, then restores the proofs. Its last phase rechecks through K1.12 in one file. The K2 files join it at the end of K2. The verifier compares the results and runs `./dev check`. Add `--phase NAME` for one trial.
* [`tools/k1_verify.py CACHE LEAN STORE --phase NAME`](../tools/k1_verify.py) runs one trial from K1. Without `--phase` it stops and points to `tools/k2_verify.py`. For the full K1 run use the merge of PR #31, `f4354fc`.

## Where this has been run

| System | Tools | Build | Proofs of K0.5 to K0.12 |
| --- | --- | ---: | ---: |
| Apple M3 Pro, macOS 27.0.1 | Python 3.12.8, Z3 4.13.0 | 21 min | 8 min |
| AMD Ryzen 3 5300U, Ubuntu 26.04.1 | Python 3.14.4, Z3 4.8.12 | 34 min | 16 min |

These runs predate K1. The [K1.12 run with an empty store](../evidence/K1.12.md#results) built and compared
the linked files of K1.8, K1.10 and K1.11 on the Mac. That check on Linux remains open.
