"""Build the proof tools on this machine from public sources: python3 -I -B tools/replay_setup.py NEW_FOLDER

docs/replay.md lists what has to be installed first. All sources, the released programs and the text of the model are
pinned. The programs and objects that this machine builds are not. Their digests go into cache/built.json, and every
replay checks the tools against it.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import dev
import host
import k03
import k03_compile
import k03_generate
from k03_pins import CHECKED, FILES, GENERATED, SWITCH, TREES

# SHA-256 of Zig's archive, then the name and SHA-256 of Lean's.
ARCHIVES = {
    ("Darwin", "arm64"): ("39f3dc5e79c22088ce878edc821dedb4ca5a1cd9f5ef915e9b3cc3053e8faefa",
                          "lean-4.24.0-darwin_aarch64",
                          "45145252e273df9dafe596ffd7093e9d1b05f7e6ee3c9b80d4a418742813c59a"),
    ("Linux", "x86_64"): ("24aeeec8af16c381934a6cd7d95c807a8cb2cf7df9fa40d359aa884195c4716c",
                          "lean-4.24.0-linux",
                          "8f2ce2aa6de5ede5847a3e9517a930ede3d6954444f44535155da3250ac7f2fc"),
}
# The two package lists have exactly the recipes in k03_sources.json. The third is release 0.17.1 of the model.
REPOSITORIES = {
    "opam-repository": ("https://github.com/ocaml/opam-repository.git", "da01f8fcf288d1fb5e87ecc68850f0c4b113f901"),
    "rocq-opam": ("https://github.com/rocq-prover/opam.git", "39ff49be3a18fbb4e1b482004f793b3d7c026a0d"),
    "sail-riscv-0.17.1": ("https://github.com/riscv/sail-riscv.git", "23337e32c831e3cb569f5c3ffd7e3bfea1c62524"),
}
BUILT = (SWITCH / "bin/rocq", SWITCH / "lib/coq", SWITCH / "lib/rocq-runtime",
         *(CHECKED / name for name in ("Config.vo", "riscv_extras.vo", "rv64d_types.vo", "rv64d.vo")))
NEEDED = "cc curl git make opam patch pkg-config rsync tar unzip z3".split()
if host.SYSTEM[0] == "Linux":
    NEEDED += ["bwrap", "ps", "xz"]


def run(*command, **options):
    print("+", *command, flush=True)
    return subprocess.run(command, check=True, **options)


def download(url, pin, folder):
    archive = folder / url.rsplit("/", 1)[1]
    run("curl", "-fsSL", "--proto", "=https", "-o", archive, url)
    k03.identify(archive, pin)
    run(*(("unzip", "-q") if archive.suffix == ".zip" else ("tar", "-xf")), archive, cwd=folder)
    archive.unlink()


def install(folder):
    zig, name, lean = ARCHIVES[host.SYSTEM]
    deps = folder / "cache/rocq"
    for path in (folder / "home", folder / "cache/binutils", deps / "bin"):
        path.mkdir(parents=True)
    download(f"https://ziglang.org/download/0.14.1/{host.ZIG_FOLDER}.tar.xz", zig, folder / "cache/binutils")
    download(f"https://github.com/leanprover/lean4/releases/download/v4.24.0/{name}.zip", lean, folder)
    (folder / name).rename(folder / "lean")
    k03.identify(folder / "cache/binutils" / host.ZIG_FOLDER / "zig", host.ZIG)
    k03.identify(folder / "lean/bin/lean", host.LEAN)
    (deps / "bin/z3").symlink_to(shutil.which("z3"))

    # Another OCaml or Rocq installation of this user has to stay out of the build, and unchanged.
    active = f"{os.environ.get('OPAM_SWITCH_PREFIX')}/bin"
    os.environ["PATH"] = os.pathsep.join(part for part in os.environ["PATH"].split(os.pathsep) if part != active)
    for name in list(os.environ):
        if re.match("OPAM|O?CAML|COQ|ROCQ|DUNE|SAIL", name):
            del os.environ[name]
    os.environ.update(HOME=str(folder / "home"), OPAMROOT=str(deps / "opam"), OPAMYES="true", OPAMNODEPEXTS="true",
                      OPAMREQUIRECHECKSUMS="true", OPAMCOLOR="never", DUNE_CACHE="disabled")
    for name, (url, commit) in REPOSITORIES.items():
        run("git", "init", "-q", deps / name)
        run("git", "-C", deps / name, "fetch", "-q", "--depth", "1", url, commit)
        run("git", "-C", deps / name, "checkout", "-q", "FETCH_HEAD")
    # Try this mirror first. It keeps package sources under their checksums, also when their own sites are gone.
    (deps / "opamrc").write_text('opam-version: "2.0"\narchive-mirrors: "https://opam.ocaml.org/cache"\n')
    run("opam", "init", "--bare", "--no-opamrc", "--config", deps / "opamrc", "--no-setup", "--shell=sh", "default",
        deps / "opam-repository")
    run("opam", "repo", "add", "--set-default", "--rank=2", "rocq-released", deps / "rocq-opam/released")
    run("opam", "switch", "create", "k03", "5.2.1", "--no-install")
    os.environ["OPAMSWITCH"] = "k03"
    packages = set(json.loads((TOOLS / "k03_sources.json").read_text())["packages"])
    run("opam", "install", *sorted(packages))
    listed = run("opam", "list", "--installed", "--columns=name,version", "--short", stdout=subprocess.PIPE, text=True)
    missing = packages - {".".join(line.split()) for line in listed.stdout.splitlines()}
    if missing:
        raise ValueError(f"not installed: {missing}")
    run("opam", "source", "sail.0.20.3", "--dir", deps / "sail-0.20.3")


def model(cache):
    for path in (GENERATED, CHECKED):
        (cache / path).parent.mkdir()
    k03_generate.generate(cache / "rocq", cache / GENERATED, own_tools=True)
    k03_compile.compile_model(cache / "rocq", cache / GENERATED, cache / CHECKED, own_tools=True)
    pins = FILES | TREES
    (cache / "built.json").write_text(json.dumps({pins[path]: k03.digest(cache / path) for path in BUILT}, indent=1))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("folder", type=Path)
    folder = parser.parse_args().folder.resolve()
    if host.SYSTEM not in ARCHIVES or sys.version_info < (3, 12):
        parser.error("expected ARM64 macOS or x86-64 Linux, and Python 3.12 or later")
    absent = [name for name in NEEDED if not shutil.which(name)]
    if absent:
        parser.error("not installed: " + " ".join(absent))
    if TOOLS.parent in folder.parents:
        parser.error("expected a folder outside the checkout")
    dev.check_git(TOOLS.parent)  # Settings such as GIT_DIR would send the downloads into another repository.
    folder.mkdir(mode=0o700)
    install(folder)
    model(folder / "cache")
    print("The tools are ready. docs/replay.md has the commands that use them.")


if __name__ == "__main__":
    main()
