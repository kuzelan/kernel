"""Compile fresh K0.3 Sail output and check Config.v. Run under supervision."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys


def digest(path: Path) -> str:
    if path.is_dir():
        files = sorted(p for p in path.rglob("*") if p.is_file())
        listing = "".join(f"{digest(p)}  {p.relative_to(path)}\n" for p in files)
        return sha256(listing.encode()).hexdigest()
    return sha256(path.read_bytes()).hexdigest()


def elaborate(model: str) -> str:
    """Repair elaboration of this exact translation. Preserve all branches."""
    # prelude/prelude.sail:103-107 and core/platform_config.sail. The list
    # type erases the upper bound m. config_trigger_index spans 0..127.
    model = model.replace("indices_to_bits (n)", "indices_to_bits (m:=m) (n)")
    model = model.replace("indices_to_bits (128)", "indices_to_bits (m:=127) (128)")
    # prelude/prelude.sail:43-47 specifies 'rocq'. This backend looks for
    # 'coq' and emits the fallback names for both truncating operations.
    model = model.replace("tdiv_int", "Z.quot").replace("tmod_int", "Z.rem")
    # core/arithmetic.sail. lowest/highest_index_of take the input width.
    model = model.replace("index_of ((autocast (T := mword)  x)",
                          "index_of (n:=n) ((autocast (T := mword)  x)")
    # extensions/Sdtrig/sdtrig_types.sail:382. make_trigger_textra and
    # returnM both use M, so bind in M before unwrap_value, not in sum.
    model = model.replace("(disabled_textra_config) ((zeros' (64)))) >>$=",
                          "(disabled_textra_config) ((zeros' (64)))) >>=")
    # postlude/step.sail. TriggerFetchInstr takes a dependent pair, not a
    # triple. Supply the existential byte width from each original payload.
    cast = "autocast (T := fun _sz => (_ * (mword _sz) * _)%type)\n"
    for width, payload in ((2, "w__11, h, 2"), (4, "w__28, w, 4")):
        model = model.replace(cast + f"                      (@existT _ _ _ (({payload}))",
                              f"\n                      (@existT _ _ {width} (({payload}))")
    # postlude/validate_config.sail. The recursive call retains orig_idx.
    return model.replace("overlaps_same_type _ (tt')", "overlaps_same_type orig_idx (tt')")


def compile_model(deps: Path, generated: Path, output: Path, own_tools: bool = False) -> None:
    """Check the model's text in every case. Skip the pins of built tools for another machine's own."""
    switch = deps / "opam/k03"
    rocq = switch / "bin/rocq"
    tools = {
        rocq: "c907e4c934e3148f9f6c51cfaff1ad9226d9c91b3a898ee27334af5552ac3113",
        switch / "lib/coq": "d632de4582ec1ef21482d5b52f6797d344ba89e00aa010144b423e090ef15f1f",
        switch / "lib/rocq-runtime": "d0fc573005bbc1d6cb1c998a49ce876497b2824ee9a8660dbe90191d6450bc43",
    }
    inputs = {
        generated / "config.json": "2527418c748ee83ef06071a74e35d482e9538a395233bf74a577f53b82aa1875",
        generated / "riscv_extras.v": "c05aef60052ccb293161c521c66c06a48c0693eaae4fca80048206445010e957",
        generated / "rv64d_types.v": "c3df7dfcacde21d588b76d984a0c94002d9d15f5256ef765e15d28cc9c4696a2",
        generated / "rv64d.v": "a408addbf5eef2f46b6f1adf02ccd9e8e255c631a595f95d8e02ee572f8b9999",
    }
    for path, expected in (inputs if own_tools else tools | inputs).items():
        actual = digest(path)
        if actual != expected:
            raise SystemExit(f"{path}: unexpected SHA-256 {actual}")
        print(actual, path, flush=True)

    output.mkdir(mode=0o700)
    for name in ("config.json", "riscv_extras.v", "rv64d_types.v"):
        (output / name).write_bytes((generated / name).read_bytes())
    model = elaborate((generated / "rv64d.v").read_text())
    (output / "rv64d.v").write_text(model)
    if digest(output / "rv64d.v") != "f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729":
        raise SystemExit("unexpected elaborated model")

    config = (Path(__file__).resolve().parents[1] / "proof/k03/Config.v").read_text()
    regions = model.split("write_reg\n     pma_regions\n")[1].split(" >>\n")[0]
    if f"Definition k03_regions : list PMA_Region :=\n{regions}." not in config:
        raise SystemExit("PMA fixture differs from sail_model_init")
    (output / "Config.v").write_text(config)
    env = dict(PATH=f"{switch}/bin:/usr/bin:/bin", HOME=str(output), TMPDIR=str(output),
               LANG="en_US.UTF-8", LC_ALL="en_US.UTF-8")
    for name in ("riscv_extras", "rv64d_types", "rv64d", "Config"):
        cmd = [rocq, "c", "-R", ".", "Riscv", name + ".v"]
        print(digest(output / (name + ".v")), *cmd, flush=True)
        subprocess.run(cmd, cwd=output, env=env, check=True)
        print(digest(output / (name + ".vo")), name + ".vo", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: k03_compile.py DEPS GENERATED NEW_OUTPUT")
    compile_model(*(Path(p).resolve() for p in sys.argv[1:]))
