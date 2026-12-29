"""Generate the K0.3 upstream Sail model in a new directory. Run under supervision."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def tree_digest(root: Path) -> str:
    files = sorted(p for p in root.rglob("*") if p.is_file())
    listing = "".join(f"{digest(p)}  {p.relative_to(root)}\n" for p in files)
    return sha256(listing.encode()).hexdigest()


def check_digest(path: Path, expected: str) -> None:
    actual = tree_digest(path) if path.is_dir() else digest(path)
    if actual != expected:
        raise SystemExit(f"{path}: unexpected SHA-256 {actual}")


def report(output: Path) -> None:
    check_digest(output / "rv64d_types.v", "c3df7dfcacde21d588b76d984a0c94002d9d15f5256ef765e15d28cc9c4696a2")
    check_digest(output / "rv64d.v", "a408addbf5eef2f46b6f1adf02ccd9e8e255c631a595f95d8e02ee572f8b9999")
    # Text inventory for these exact sources. Check transitive dependencies
    # separately in Rocq with Print Assumptions on each theorem.
    text = (output / "rv64d.v").read_text()
    declarations = re.findall(r"^Axiom\b.*?\.$", text, re.MULTILINE | re.DOTALL)
    inventory = output / "axioms.txt"
    inventory.write_text("\n".join(declarations) + "\n")
    check_digest(inventory, "329db7e52f39a9353462f9a10db6570c8133d5d976a9bf3889771ac976656bdf")
    print(len(declarations), "explicit Axiom declarations")
    for name in ("config.json", "riscv_extras.v", "rv64d_types.v", "rv64d.v", "axioms.txt"):
        print(digest(output / name), name)


def generate(deps: Path, output: Path, own_tools: bool = False) -> None:
    """Check the inputs and the generated text in every case. Skip the pins of built tools for another machine's own."""
    source = deps / "sail-riscv-0.17.1"
    switch = deps / "opam/k03"
    sail = switch / "bin/sail"
    support = source / "handwritten_support/riscv_extras.v"
    backend = deps / "sail-0.20.3/src/sail_coq_backend"
    patch = Path(__file__).resolve().parents[1] / "proof/k03/sail.patch"
    plugins = switch / "share/libsail/plugins"
    tools = {
        plugins: "dcb71196f1791fd3956e7415d06aadf54fb3b037e1d14840b6bb4088cc0c3c88",
        switch / "bin/dune": "96c82a7deb8234866d04efdefabc020f78507fd8ec415114d37609dcbf06053c",
        switch / "bin/ocamlopt": "ee604860c96d0bf992af933baf3f01d756df1d0a8f1fddf13ca38a7463c5f2ff",
        sail: "a5a79a8641cdd62ab5b4f5f05bd3c77c2e6d7a8ae2a8317e07e6517359c2624d",
        deps / "bin/z3": "f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0",
    }
    inputs = {
        backend / "dune": "7c837337ccf53525a4b2e35761fc56e12bac8d83dea72a0bbe5af7a242c0eb92",
        backend / "pretty_print_coq.ml": "3863856c7015e919b1dc253bbc8b49f205b679a2fd70404489a022c8b55ccfe3",
        backend / "sail_plugin_coq.ml": "eebd8676139583bbf1404a5220831e8f60b37492fcfd06067ed595317e746b0c",
        patch: "c97973d0fc6ec5a49a6a4f7d3391903f85b82c48795daa3ed54a0cc74ed83586",
        source / "model": "bcc7f5cfd3dbdd11533ba344a4afe6be60e57f9d6cfc1294afa4b7b81bb86941",
        switch / "share/sail/lib": "303a3972fdda8ebdfba5ddb2a03f7a3cbeb5cb7866c710bd5727c628d6315ec5",
        support: "c05aef60052ccb293161c521c66c06a48c0693eaae4fca80048206445010e957",
    }
    for path, pin in (inputs if own_tools else tools | inputs).items():
        check_digest(path, pin)

    output.mkdir(mode=0o700)
    config = output / "config.json"
    config.write_bytes(subprocess.check_output([
        sys.executable, "-I", "-B", Path(__file__).with_name("k03_config.py"), source,
    ]))
    check_digest(config, "2527418c748ee83ef06071a74e35d482e9538a395233bf74a577f53b82aa1875")
    # From upstream model/CMakeLists.txt. rv64d is only the output prefix.
    cmd = [
        sail, "--strict-var", "--strict-bitvector", "--strict-exponentials",
        "--require-version", "0.20.3", "--memo-z3-path", output / "sail_smt_cache",
        "--drocq-undef-axioms", "--rocq", "--rocq-lib", "riscv_extras",
        "--rocq-output-dir", output, "-o", "rv64d", "--config", config,
        "--all-modules", "riscv.sail_project",
    ]
    print(*cmd, flush=True)
    env = {
        "PATH": f"{deps}/bin:{switch}/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin",
        "LANG": "en_US.UTF-8", "LC_ALL": "en_US.UTF-8",
        "HOME": str(output), "TMPDIR": str(output), "SAIL_DIR": str(switch / "share/sail"),
    }
    # Build only a private Rocq backend. Sail 0.20.3 rejects two register
    # type names containing pairs. Keep every upstream model file untouched.
    build = output / "backend"
    build.mkdir()
    for name in ("pretty_print_coq.ml", "sail_plugin_coq.ml", "dune"):
        (build / name).write_bytes((backend / name).read_bytes())
    (build / "dune-project").write_text(
        "(lang dune 3.21)\n(using dune_site 0.1)\n(wrapped_executables false)\n"
        "(package (name sail_coq_backend))\n"
    )
    subprocess.run(["/usr/bin/patch", "-p1", "-i", patch], cwd=build, env=env, check=True)
    check_digest(build / "pretty_print_coq.ml",
                 "927b96888aa488c9acdde00eb502e84167d73eadfaa0d8c08933cf6998c4dc27")
    plugin = build / "_build/default/sail_plugin_coq.cmxs"
    subprocess.run([switch / "bin/dune", "build", "--root", ".", "--profile", "release",
                    "-j1", plugin.name], cwd=build, env=env, check=True)
    if not own_tools:
        check_digest(plugin, "ada1a58d1c5263cf7ab6c69b69887f0795e644cf0ccbd62e8655ba9eb1f082e7")
    print(digest(plugin), plugin.name, flush=True)
    # Preserve directives used by the Sail standard library for other targets.
    private = output / "plugins"
    private.mkdir()
    for original in plugins.glob("*.cmxs"):
        selected = plugin if original.name == plugin.name else original
        (private / original.name).write_bytes(selected.read_bytes())
    env["SAIL_PLUGIN_DIR"] = str(private)
    subprocess.run(cmd, cwd=source / "model", env=env, check=True)
    (output / support.name).write_bytes(support.read_bytes())
    report(output)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: k03_generate.py DEPS NEW_OUTPUT")
    generate(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
