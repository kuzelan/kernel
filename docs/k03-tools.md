# K0.3 host tools

[K0.3 record](../evidence/K0.3.md) · [ISA input](k03-sail.md) · [Harness](harness.md)

This page describes the tools on the maintainer’s machine, which the checkpoints use. To build the same versions on another machine, see [Replay the proofs](replay.md).

The assembler and linker come from one [Zig distribution](https://ziglang.org/download/index.json). The proof toolchain combines [Sail 0.20.3](https://github.com/rems-project/sail/tree/3df54034910b31a1e00d948ee965b2e9603d68e0), [Rocq 9.1.1](https://github.com/rocq-prover/rocq/tree/V9.1.1) and [Sail's stdpp library](https://github.com/rems-project/coq-sail/tree/e7b914cddc032e3676eebd87a808229828013e9c). Keep the [K0.2 QEMU 11.2.50 pin and recipe](k02-profile.md#simulator-pin) at `096b0687e608d8b29fb16768af27c46bb4a44da1`. No simulator run is required for tool setup. All 16 target checks remain open.

## Replay the candidate

From the root of a checkout containing the complete K0.3 inputs, run this command with the pinned host Python. Use the same command in a separate clean checkout of the same revision. The verifier computes the input inventory for that run. The [maintainer’s decision](../evidence/K0.3.md#maintainer-decision) cites the earlier reviewed inventory. Keep the temporary directory outside the checkout and leave the checkout and tool cache stable during the run.

```sh
python3 -I -B tools/k03_verify.py "$HOME/dev/kuzelan/kernel-k03-tools-v1/cache"
```

The default [verifier](../tools/k03_verify.py) checks installed pins, then supervises and audits five trials in fresh copies. The witness, proof, restore and replay must exit zero. The destination-register mutation must exit one after the changed instruction retires and Rocq rejects the specified x5 obligation. The verifier checks the records against the candidate manifest and the [fixed predictions](../evidence/K0.3.md#witness-and-distinguishing-control). It also runs `./dev check`, `./dev impact K0.3` and `./dev metrics K0.3`. Inspect the summary printed on completion and the corresponding trial logs. The local `.evidence` directory must be ignored, untracked and mode 0700. The verifier creates it when absent.

To run the witness, proof, mutation, restoration and clean replay in three fresh builds, use this command for the candidate and its independent clean reproduction.

```sh
python3 -I -B tools/k03_verify.py "$HOME/dev/kuzelan/kernel-k03-tools-v1/cache" --three-build
```

All three trials run in Universal mode (`--universal`). The first clean proof includes the witness. The mutation must retire the changed instruction and both Step and Universal must reject the x5 obligation. The restored build reruns the witness and full proof as the clean replay. The verifier compares the two clean Universal builds and records the mapping from five obligations to three trials in its `k03-verification-v2` summary.

Only the five-build plan runs an independent direct-only witness and direct-only replay. It also compares the clean direct-only witness with the clean Universal proof for identical binaries, shared artifacts and common non-link stage transcripts. The three-build plan omits these checks. Use five builds for changes to the driver, mode selection, auditing or cross-mode comparisons. The default five-build plan writes the original v1 summary format. Both plans include the harness, impact and metrics checks.

The verifier uses the cache read-only. It budgets the cache prefix, its trial evidence and temporary work together. Pass `--also-count` with any additional archived inputs or related evidence that count toward the 20 GiB working-storage limit. A failed pin check, unexpected outcome or missing resource measurement leaves the run incomplete.

## Offline rebuild

Use the reference ARM64 macOS 27.0.1 (26A434) host profile with Python 3.15.2 on `PATH`, opam 2.6.1 at `/opt/homebrew/bin/opam`, Apple Clang 21.0.0, GMP 6.3.0, pkg-config 3.0.11, Git, make and standard macOS utilities. The installer checks the Python and opam executable digests and uses the Homebrew and system directories for host utilities. The exact profile depends on those host tools, their libraries and the macOS SDK. The archive collection supplies Zig 0.14.1, CMake 4.1.2, Z3 5.5.0, Sail RISC-V 0.17.1, the opam snapshots and their package and auxiliary source archives. The pinned switch includes OCaml 5.2.1, Dune 3.23.1, Sail 0.20.3, Rocq 9.1.1 and the associated libraries.

The installer derives its prefix from the invoking account's home directory. With a normal `HOME`, the prefix is `$HOME/dev/kuzelan/kernel-k03-tools-v1` and the verifier's cache argument is its `cache` subdirectory. The prefix itself must be absent before setup and must have an existing parent outside Git with no symlink ancestors. Installed tool digests depend on the absolute prefix and host. Copying an installed switch or changing `HOME` does not reproduce it at a new location. If the prefix already exists, use [the replay command](#replay-the-candidate) with its verified cache. A fresh build at the same path requires a separately arranged absence of the prefix. The installer leaves an existing prefix in place. Retain failed prefixes and logs for diagnosis.

Use a local archive collection at an absolute, symlink-free path. Preserve the relative file layout specified in [the source manifest](../tools/k03_sources.json).

```text
binutils/zig-aarch64-macos-0.14.1.tar.xz
rocq/upstream.tgz
rocq/cmake.tgz
rocq/z3.zip
rocq/opam/repo/default.tar.gz
rocq/opam/repo/rocq-released.tar.gz
rocq/opam/download-cache/
```

The original installer cache can supply these files if it still matches the manifest. An authorised copy of the collection works from a separate checkout. Preserve the exact relative links within `download-cache` when copying it, for example with `cp -RP`. Include every listed entry and keep extra files out of that directory. Both repository tarballs are exact snapshots of the recipes and auxiliary files used in the build. A current download from the same repository URL may give different bytes. The installer requires the complete collection before it can build and has no download fallback.

Set `K03_ARCHIVES` to the absolute path of that collection, then run this command from the candidate checkout.

```sh
python3 -I -B tools/k03_setup.py "${K03_ARCHIVES:?Set K03_ARCHIVES to the local archive collection}"
```

The [installer](../tools/k03_setup.py) verifies the source manifest, the six archive digests, the package source entries and their relative symlinks. It checks the selected recipes and auxiliary files against the manifest and installs exactly the listed package versions using the extracted local repositories and download cache. Fetching is disabled in opam and the new switch has its own home, environment and temporary directories. The installer rebuilds the patched Sail Rocq backend, generates the model in `cache/model/full`, compiles it in `cache/checked/full` and runs the [strict pin check](../tools/k03_pins.py). After successful setup, run [the replay command](#replay-the-candidate).

Setup writes `setup.log` and `samples.jsonl` in the new prefix. The supervisor applies the [setup limits](../evidence/K0.3.md#limits-set-before-builds), with a 5 GiB cap on the prefix and a 20 GiB aggregate cap for the prefix, archive collection and any additional paths named with `--also-count`. Storage and process measurements are sampled, so they can miss transient peaks. Preserve mismatches and the corresponding logs. Replacing a pin requires separate review and replay.

## Pin provenance

The source manifest records the archive collection and package recipe digests from the original setup. The current profile's executable, library and compiled-model pins come from the first calibration at the canonical prefix. See the [K0.3 record](../evidence/K0.3.md) for the input revisions and run evidence. The five generated outputs (`config.json`, `riscv_extras.v`, `rv64d_types.v`, `rv64d.v` and `axioms.txt`) matched the historical outputs. The checked sources, `.glob` files and rebuilt patched Sail plugin also matched. The four compiled model `.vo` files had different raw digests. The canonical host pins cover the new Rocq binaries and library trees used to load them. A comparison at an earlier temporary prefix found changes consistent with recorded dependency digests in the inspected Rocq containers. That diagnostic applies to the earlier pair only. Exact reproducibility of the current profile requires a strict rebuild and replay against the calibrated pins.

Hash matches establish the identity of the checked inputs and outputs relative to these recorded digests. The distribution channels, host, compiler, opam recipes, native plugins, Sail translation, libraries and Rocq remain in the trust boundary. The pin checks provide no signature validation, translation correctness or processor qualification.

## Historical installation recipe

The following material preserves the first in-checkout setup and its measurements. Its commands use network downloads and its pins describe the historical local build. For the canonical offline profile use [the current rebuild instructions](#offline-rebuild).

## Isolated installation

The reference host used ARM64 macOS 27.0.1, Python 3.15.2, Apple Clang 21.0.0, opam 2.6.1, GMP 6.3.0 and pkg-config 3.0.11. Start with those host dependencies, Git, make and standard macOS utilities available. Run the blocks in order in **one fresh shell** from a clean checkout with authorised network access. Start it with `/usr/bin/env -i PATH=/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin /bin/sh`. Use an external supervisor to enforce the [setup limits](../evidence/K0.3.md#limits-set-before-builds) across the whole sequence (3,600 s, four build jobs, 8 GiB RSS per process, 20 GiB additional storage). Capture times, peaks and failures separately. The commands alone do not enforce these limits. Leave the calling environment and global opam switch untouched.

```sh
set -eu
umask 077
mkdir -p .cache
mkdir .cache/binutils .cache/rocq
r="$PWD/.cache/rocq"
mkdir "$r/bin" "$r/home" "$r/tmp" "$r/clang"
export HOME="$r/home" TMPDIR="$r/tmp" CLANG_MODULE_CACHE_PATH="$r/clang"
export OPAMROOT="$r/opam" OPAMJOBS=2 OPAMDOWNLOADJOBS=2 OPAMCOLOR=never
export LANG=en_US.UTF-8 LC_ALL=en_US.UTF-8 GIT_TERMINAL_PROMPT=0
export GIT_CEILING_DIRECTORIES="$r" PATH="$r/bin:$r/opam/k03/bin:$PATH"
check_file() {
  printf '%s  %s\n' "$2" "$1" | shasum -a 256 -c -
}
fetch_checked() {
  /usr/bin/curl -qfsSL --proto '=https' --max-time 150 -o "$1" "$2"
  check_file "$1" "$3"
}

cd .cache/binutils
z=zig-aarch64-macos-0.14.1
fetch_checked "$z.tar.xz" "https://ziglang.org/download/0.14.1/$z.tar.xz" \
  39f3dc5e79c22088ce878edc821dedb4ca5a1cd9f5ef915e9b3cc3053e8faefa
test "$(wc -c < "$z.tar.xz")" -eq 45903552
tar -xf "$z.tar.xz" "$z/zig" "$z/LICENSE"
zig="$PWD/$z/zig"
check_file "$zig" b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593
"$zig" version
"$zig" -cc1as -version
"$zig" ld.lld --version
```

Expect Zig 0.14.1, LLVM 19.1.7 and LLD 19.1.7 (zig-bootstrap `de1b01a8c1dddf75a560123ac1c2ab182b4830da`). Keep `$zig` as the absolute executable path. The next block provides [sail-riscv 0.17.1](https://github.com/riscv/sail-riscv/tree/23337e32c831e3cb569f5c3ffd7e3bfea1c62524), CMake and Z3. Keep both binary distributions intact.

```sh
cd "$r"
fetch_checked upstream.tgz https://codeload.github.com/riscv/sail-riscv/tar.gz/refs/tags/0.17.1 \
  f0c4a6152501b4d8f889ac615411b3561277f8664546283d848a6c5db0230dcd
fetch_checked cmake.tgz https://github.com/Kitware/CMake/releases/download/v4.1.2/cmake-4.1.2-macos-universal.tar.gz \
  3be85f5b999e327b1ac7d804cbc9acd767059e9f603c42ec2765f6ab68fbd367
fetch_checked z3.zip https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-arm64-osx-13.3.zip \
  ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b
tar -xzf upstream.tgz
tar -xzf cmake.tgz
unzip -q z3.zip
ln -s ../cmake-4.1.2-macos-universal/CMake.app/Contents/bin/cmake bin/cmake
ln -s ../z3-5.5.0-arm64-osx-13.3/bin/z3 bin/z3
check_file bin/cmake 7fe35db47a04d840a8b842ede10996b83b471d09625185722bc304cc087d06a4
check_file bin/z3 f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0
cmake --version
z3 --version
```

## OCaml switch and checker

The initial Sail install selected Dune 3.25.0 and was interrupted. Rocq runtime 9.1.1 requires Dune below 3.24. Pin 3.23.1 from the start. The following makes the observed dependency versions explicit. Use the [default](https://opam.ocaml.org/) and [Rocq](https://rocq-prover.org/opam/released/) repositories with opam checksum verification. Do not mark packages as installed artificially.

```sh
opam init --bare --no-opamrc --no-setup --yes --shell=sh
opam switch create k03 5.2.1 --yes --no-install
opam repo add --yes --all-switches rocq-released https://rocq-prover.org/opam/released
export OPAMSWITCH=k03
opam install --yes --no-depexts \
  ocaml-base-compiler.5.2.1 ocaml.5.2.1 ocaml-config.3 ocaml-options-vanilla.1 \
  dune.3.23.1 dune-private-libs.3.23.1 dune-site.3.23.1 dyn.3.23.1 fs-io.3.23.1 \
  ordering.3.23.1 stdune.3.23.1 top-closure.3.23.1 \
  base64.3.5.2 conf-findutils.1 conf-gmp.5 conf-pkg-config.5 csexp.1.6.0 \
  lem.2026-05-01 linenoise.1.5.1 linksem.0.8 num.1.6 ocamlbuild.0.16.1 \
  menhir.20260209 menhirCST.20260209 menhirGLR.20260209 menhirLib.20260209 \
  menhirSdk.20260209 ocamlfind.1.9.8 ocamlgraph.2.2.0 omd.1.3.2 \
  ott.0.34 pp.2.0.0 pprint.20230830 yojson.3.0.0 zarith.1.14 \
  sail.0.20.3 libsail.0.20.3 sail_maker.0.20.3 sail_output.0.20.3 \
  sail_c_backend.0.20.3 sail_coq_backend.0.20.3 sail_doc_backend.0.20.3 \
  sail_latex_backend.0.20.3 sail_lean_backend.0.20.3 sail_lem_backend.0.20.3 \
  sail_ocaml_backend.0.20.3 sail_smt_backend.0.20.3 sail_sv_backend.0.20.3
opam install --yes --no-depexts dune.3.23.1 rocq-core.9.1.1 rocq-runtime.9.1.1 \
  rocq-stdlib.9.0.0 rocq-stdpp.1.13.0 rocq-stdpp-bitvector.1.13.0 rocq-sail-stdpp.0.20.3
opam list --installed --columns=name,version --short > packages.txt
awk '{print $1 "." $2}' packages.txt | LC_ALL=C sort > versions.txt
check_file versions.txt 502bba561d1d21f09477d25a7b4e3b5c21ca788641abcc5163cd67f155166b04
ocamlopt -version
dune --version
sail --version
sail --dir
rocq --version
rocq c -where
```

## Compare the installation

The list covers 60 packages including six base packages. Repository archives change over time. Compare the source archives in `opam/download-cache` with the following SHA-256 values. Use `shasum -a 256 opam/download-cache/*/*/*` to locate them by content.

```text
2d0f8090951a97a2c0e5b8a11e90096c0e1791d2e471e4a67f87e3b974044cd0  ocaml-5.2.1.tar.gz
93b4e7157f6ba8feb61cfc5f86008efd2c59037ba78a017d92b4abf30632348f  dune-3.23.1.tbz
0b223ed83f521ad87eaacd88186390fbaf0b944f63c6a04a3ebdf96a1ff5a60c  sail-0.20.3.tbz
35cd03fc4193969b1cce01190340e5c129c1ba8f02242a9e6dff4b83be118759  rocq-9.1.1.tar.gz
1ab6adc42dfc651ddc909604bae1a54ff5623cda837f93677a8b12aab9eec711  stdlib-9.0.0.tar.gz
c7bec4536187ff8dc401efae828f1f5d1d4e3f32f46eca907ffa98f829011d00  stdpp-1.13.0.tar.gz
1a0e226608ac84add6cd1f61a11637ea9db5e00e1551b2070945310078c9e031  coq-sail 0.20.3.tar.gz
```

These last checks identify the **local build**. Installation paths, host libraries, build metadata and opam repository changes can affect the result. A fresh build with the same versions may still differ. Preserve differences and review and replay any changed pins separately. A mismatch blocks exact reproduction.

```sh
shasum -a 256 opam/repo/*.tar.gz opam/k03/share/libsail/plugins/*.cmxs
shasum -a 256 -c - <<'PINS'
83a68114eb4dac4d3fdbb94f995d17deb6a0271166ab2084a081fefa4d73785a  opam/k03/bin/ocamlopt
ac2658e7725486a254e72a287350ab0fe3d24aa542fe2a7c2529199571344ac0  opam/k03/bin/sail
71a49d5baa73d0ce60487f1c98fb7418e98ad0b26a5001b6199d5be53971e6d9  opam/k03/share/libsail/plugins/sail_plugin_coq.cmxs
5d1545e4c792ed52df57e71248ec6e3b422edda287bdb5cfd6dc7aa4d1f56463  opam/k03/bin/rocq
f6f8e465db6db0b0d63aaa07c6526bc4df3b48c2f1c16c9b161dcd1114b22680  opam/k03/bin/rocqchk
189ae464beba9d7fd26bcfdfc7f51fdd6f0e51d204fe6ee5b2d3b71283abbe43  opam/k03/lib/rocq-runtime/rocqworker
PINS
```

The local opam repository archive digests were `484f588fa7969a1f4f0cf148f3606996a17a651b42329c65a03354b0602344a5` (default) and `891770f685971989b4600baffdd9d482ed5f7a6995b98c23ddfe2e7d55f266af` (rocq-released). These are observations of mutable repositories. The host, distribution channels, package recipes, libraries, plugins and tools remain trusted. No independent signature check, compiler verification or translation correctness follows from matching hashes. End this shell before starting harness trials, which need a temporary directory outside the checkout.

## Setup measurements

* Zig download, extraction and version checks took 9.933 s. A separate empty-object capability probe took 0.180 s. Peak reported RSS was 70,057,984 bytes and cache usage was 235,256 KiB.
* The Sail and Rocq assessment took 915.36 s through the upstream support build, including overlapping tasks, waits and retries. The OCaml switch, pinned Sail and Rocq package stages took 187.58, 265.19 and 310.30 s respectively. Maximum reported RSS was 1,127,546,880 bytes and sampled storage peaked at 2,846,960 KiB. The first configure attempts lacked CMake and then Sail. Install both before any configure check. The upstream archive also inherited the parent checkout's Git description until the check used `-DCMAKE_DISABLE_FIND_PACKAGE_Git=TRUE`.
* These are measurements of the original setup, including its probes. The consolidated recipe above has no independent clean rebuild result. Sampling can miss transient peaks and two opam jobs do not bound all nested processes. No trial cost, proof or resource guarantee follows.
