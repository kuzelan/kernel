"""Verify the fixed K0.3 reference-host cache before using its checked model."""

from hashlib import file_digest, sha256
from pathlib import Path
from os.path import normpath
import sys


SWITCH = Path("rocq/opam/k03")
SOURCE = Path("rocq/sail-riscv-0.17.1")
BACKEND = Path("rocq/sail-0.20.3/src/sail_coq_backend")
GENERATED = Path("model/full")
CHECKED = Path("checked/full")
CONFIG = "2527418c748ee83ef06071a74e35d482e9538a395233bf74a577f53b82aa1875"
EXTRAS = "c05aef60052ccb293161c521c66c06a48c0693eaae4fca80048206445010e957"
TYPES = "c3df7dfcacde21d588b76d984a0c94002d9d15f5256ef765e15d28cc9c4696a2"
PATCHED_PLUGIN = "ada1a58d1c5263cf7ab6c69b69887f0795e644cf0ccbd62e8655ba9eb1f082e7"

# These three links are installed by the reference recipe. Pin both the link
# destination and its contents. The pinned trees contain regular files only.
LINKS = {
    Path("rocq/bin/cmake"): "../cmake-4.1.2-macos-universal/CMake.app/Contents/bin/cmake",
    Path("rocq/bin/z3"): "../z3-5.5.0-arm64-osx-13.3/bin/z3",
    SWITCH / "bin/ocamlopt": "ocamlopt.opt",
}

FILES = {
    Path("binutils/zig-aarch64-macos-0.14.1/zig"): "b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593",
    Path("rocq/bin/cmake"): "7fe35db47a04d840a8b842ede10996b83b471d09625185722bc304cc087d06a4",
    Path("rocq/bin/z3"): "f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0",
    SWITCH / "bin/dune": "96c82a7deb8234866d04efdefabc020f78507fd8ec415114d37609dcbf06053c",
    SWITCH / "bin/ocamlopt": "ee604860c96d0bf992af933baf3f01d756df1d0a8f1fddf13ca38a7463c5f2ff",
    SWITCH / "bin/sail": "a5a79a8641cdd62ab5b4f5f05bd3c77c2e6d7a8ae2a8317e07e6517359c2624d",
    SWITCH / "bin/rocq": "c907e4c934e3148f9f6c51cfaff1ad9226d9c91b3a898ee27334af5552ac3113",
    SWITCH / "bin/rocqchk": "83e869b63d4995be4eb1c3c6a4f1bceddde418ab28fa9531eb02babb9faab9f5",
    SWITCH / "lib/rocq-runtime/rocqworker": "79ae1ddcdc3169264a94003f6c198538698f726cce78c482a585af00935d21f7",
    SOURCE / "config/config.json.in": "5bc2e10f2e124d2c6e2fb60f3cbec6499210e62985d13c638289c58b96da70f4",
    SOURCE / "handwritten_support/riscv_extras.v": EXTRAS,
    BACKEND / "dune": "7c837337ccf53525a4b2e35761fc56e12bac8d83dea72a0bbe5af7a242c0eb92",
    BACKEND / "pretty_print_coq.ml": "3863856c7015e919b1dc253bbc8b49f205b679a2fd70404489a022c8b55ccfe3",
    BACKEND / "sail_plugin_coq.ml": "eebd8676139583bbf1404a5220831e8f60b37492fcfd06067ed595317e746b0c",
    GENERATED / "backend/pretty_print_coq.ml": "927b96888aa488c9acdde00eb502e84167d73eadfaa0d8c08933cf6998c4dc27",
    GENERATED / "backend/_build/default/sail_plugin_coq.cmxs": PATCHED_PLUGIN,
    GENERATED / "plugins/sail_plugin_coq.cmxs": PATCHED_PLUGIN,
    GENERATED / "config.json": CONFIG,
    GENERATED / "axioms.txt": "329db7e52f39a9353462f9a10db6570c8133d5d976a9bf3889771ac976656bdf",
    GENERATED / "riscv_extras.v": EXTRAS,
    GENERATED / "rv64d_types.v": TYPES,
    GENERATED / "rv64d.v": "a408addbf5eef2f46b6f1adf02ccd9e8e255c631a595f95d8e02ee572f8b9999",
    CHECKED / "config.json": CONFIG,
    CHECKED / "Config.v": "14dd3d562307a2f2d76c60edefb8c4ee7c0d4d3aa530593ec3ecb7fa5f7a456f",
    CHECKED / "Config.glob": "c26a597aa29a2b3b5707f462f15a7746367733ceb640c11ff2a1dc66771dc190",
    CHECKED / "Config.vo": "132d6b30ad704079198938969e251d1c10afd4510de242bd0d6df58b125a4932",
    CHECKED / "riscv_extras.v": EXTRAS,
    CHECKED / "riscv_extras.glob": "02f130956363e5da9e6bfcf9112ad051e4635ed1cbaf201c5a394b55323267df",
    CHECKED / "riscv_extras.vo": "6c337085d2e1d915c3c4658cd47858c233af214b88e40801ba6798ffedf895da",
    CHECKED / "rv64d_types.v": TYPES,
    CHECKED / "rv64d_types.glob": "67f9104da18fe01625af7ce5871702eaa748f4a549d45f5f72e3cab02b9f4f6d",
    CHECKED / "rv64d_types.vo": "08cf9c5ad0b84f238e6d0080febba27a38df77e7034eba749130c4f6219cf544",
    CHECKED / "rv64d.v": "f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729",
    CHECKED / "rv64d.glob": "5753c88e70ad2481f8eb056bef9b4f2028dfe0e254f8172d42d04643ecb95898",
    CHECKED / "rv64d.vo": "6abc9fe16d409e67f924acd24f4e86cfa80162e90162512a37bc3e2964965a30",
}

TREES = {
    SOURCE / "model": "bcc7f5cfd3dbdd11533ba344a4afe6be60e57f9d6cfc1294afa4b7b81bb86941",
    SWITCH / "share/sail/lib": "303a3972fdda8ebdfba5ddb2a03f7a3cbeb5cb7866c710bd5727c628d6315ec5",
    SWITCH / "share/libsail/plugins": "dcb71196f1791fd3956e7415d06aadf54fb3b037e1d14840b6bb4088cc0c3c88",
    GENERATED / "plugins": "daefdbafc9daf0f0f2bbd1af1a597959dd7fd60dd50a366fefc001665a9b82de",
    SWITCH / "lib/coq": "d632de4582ec1ef21482d5b52f6797d344ba89e00aa010144b423e090ef15f1f",
    SWITCH / "lib/rocq-runtime": "d0fc573005bbc1d6cb1c998a49ce876497b2824ee9a8660dbe90191d6450bc43",
}


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular file: {path}")
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def listing_digest(entries):
    listing = "".join(f"{entries[name]}  {name}\n" for name in sorted(entries))
    return sha256(listing.encode()).hexdigest()


def tree_digest(root):
    def fail(error):
        raise error

    files = {}
    for directory, _, names in root.walk(on_error=fail):
        for name in names:
            path = directory / name
            files[path.relative_to(root)] = digest(path)
    return listing_digest(files)


def verify(cache):
    cache = cache.resolve(strict=True)
    for directory, suffixes in ((GENERATED, {".v"}), (CHECKED, {".v", ".glob", ".vo"})):
        names = {p.name for p in (cache / directory).iterdir() if p.suffix in suffixes}
        expected = {p.name for p in FILES if p.parent == directory and p.suffix in suffixes}
        if names != expected:
            raise ValueError(f"{directory}: unexpected model file set: {sorted(names ^ expected)}")
    pins = FILES | TREES
    for relative, expected in pins.items():
        path = cache / relative
        if path.parent.resolve(strict=True) != path.parent:
            raise ValueError(f"unexpected linked directory: {path.parent}")
        if relative in LINKS:
            if str(path.readlink()) != LINKS[relative]:
                raise ValueError(f"unexpected link target: {path}")
            path = Path(normpath(path.parent / LINKS[relative]))
            if path.resolve(strict=True) != path:
                raise ValueError(f"unexpected linked target: {path}")
        if relative in TREES:
            if path.is_symlink() or not path.is_dir():
                raise ValueError(f"expected directory: {path}")
            actual = tree_digest(path)
        else:
            actual = digest(path)
        if actual != expected:
            raise ValueError(f"{relative}: expected SHA-256 {expected}, got {actual}")
    print(f"K0.3 cache verified: {len(pins)} pins, SHA-256 {listing_digest(pins)}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: k03_pins.py CACHE")
    try:
        verify(Path(sys.argv[1]))
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
