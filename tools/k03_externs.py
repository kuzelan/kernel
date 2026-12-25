"""Recheck the pinned Sail model and proofs with universal externals.

Run after k03_callbacks.py and k03_coverage.py in the disposable trial.
Pass the model directory and Config, Linked, Effects, Start, Witness and
Step paths in import order. Compile Universal.v separately with rocq c -R
. Riscv in the fresh output directory.
"""

from hashlib import sha256
from pathlib import Path
import re
import sys


MODEL = "f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729"
WITNESS = """Proof.
  intros. first [exact false | exact tt | exact (mword_of_int 0)
    | exact (mword_of_int 0, false) | exact (mword_of_int 0, mword_of_int 0)
    | exact (returnM tt) | exact (returnM (mword_of_int 0))].
Defined.
"""


ABOUT = ("try_step", "maximal_step", "exact_sites", "guarded_exact_sites", "first_instruction_exact")
# The pinned sources have simple comments and string literals. In particular
# keep the diagnostic string "postlude/fetch.sail:..." byte for byte.
TOKEN = re.compile(r'"[^"]*"|\(\*.*?\*\)|(?:(Lift|rv64d)\.)?([a-zA-Z_][\w\']*)', re.S)


def read(path: Path) -> str:
    data = path.read_bytes()
    print(sha256(data).hexdigest(), path)
    return data.decode()


def combined_step(path: Path, model: str) -> str:
    """Share Replay's Step prefix, then check the fixed x5 result once."""
    step = read(path)
    lifted = read(path.with_name("Lifted.v"))
    guard = read(path.with_name("Guard.v"))
    replay = read(path.with_name("Replay.v"))
    callbacks = read(Path("proof/k03/Callbacks.v"))
    coverage = read(Path("proof/k03/Coverage.v"))

    prefix, tail = step.split("Definition witness_x5 ")
    imports, rest = prefix.split("Definition rd_ev ")
    # Replay also copies all of Step's reports except the last. Keep those
    # copies, then append only the final report from the original Step.
    fixed, reports = tail.split("Print Assumptions ", 1)
    early, last = ("Print Assumptions " + reports).rsplit("Print Assumptions ", 1)
    if last.strip() != "first_instruction_exact.":
        raise ValueError("missing fixed postcondition report")
    expected = (imports + "From K03 Require Import Lifted.\n" + guard +
                "Local Open Scope list_scope.\nDefinition rd_ev " + rest +
                early + "\n" + callbacks + coverage)
    if replay != expected:
        raise ValueError("Replay differs from guarded Step prefix and callback proofs")

    # The libraries are already loaded. Restore Lifted's own local imports
    # and scopes, especially Defs for write_reg and bind notation. Flatten
    # its definitions since a module cannot occur inside K03Externals.
    header = model[:model.index("Definition __id")].replace(
        "Import Defs.", "From Riscv Require Import rv64d.\nImport Defs.")
    if not lifted.startswith(header + "\nInductive Call "):
        raise ValueError("unexpected Lifted imports")
    call, module = lifted[header.index("Import Defs."):].split("Module Lift.\n")
    body, erasure = module.split("End Lift.\n")
    names = set(re.findall(r"^Definition (\w+)", body, re.M))
    originals = set(re.findall(r"^Definition guarded_(\w+)", guard, re.M))
    if len(names) != 12 or len(originals) != 17 or not names <= originals:
        raise ValueError("unexpected lifted or guarded definitions")

    def qualify(m: re.Match) -> str:
        if m[1] == "Lift" and m[2] in names:
            return "lifted_" + m[2]
        if m[1] == "rv64d" and m[2] in originals:
            return m[2]
        if m[1]:
            raise ValueError(f"unexpected qualified reference {m[0]}")
        return m[0]

    body = TOKEN.sub(lambda m: "lifted_" + m[2] if m[2] in names else m[0], body)
    return ("Section LiftInstrumentation.\n" + call + body + TOKEN.sub(qualify, erasure) +
            "End LiftInstrumentation.\n\n" + TOKEN.sub(qualify, replay) +
            "\nDefinition witness_x5 " + fixed + "Print Assumptions " + last)


def generate(model_dir: Path, output: Path, *proofs: Path) -> None:
    raw = (model_dir / "rv64d.v").read_bytes()
    if sha256(raw).hexdigest() != MODEL:
        raise SystemExit("unexpected elaborated rv64d.v")
    model = raw.decode()
    externals = re.findall(r"^Axiom (\w+) (:[^.]*)\.", model, re.M)
    if len(externals) != 83:
        raise SystemExit("unexpected external declarations")
    prefix, body = model.split("Axiom ", 1)
    # Exported hints are forbidden inside a Rocq section. Keep the same
    # 76 unfolding hints available locally throughout the second check.
    body = body.replace("#[export] Hint Unfold ", "#[local] Hint Unfold ")
    parts = [prefix, "Section K03Externals.\nVariable ", body.replace("Axiom ", "Variable ")]
    libraries = []
    reports = []

    def load_library(match: re.Match) -> str:
        # Keep the import order at each proof site, but load libraries before
        # the Section. Rocq warns against using Require inside a section.
        libraries.append(match.group().replace("Require Import", "Require") + "\n")
        return f"Import {match[1]}."

    # Inline the local dependencies only. Query the exported constants after
    # Rocq has abstracted each over its transitive section dependencies.
    included = {"rv64d_types", "rv64d"}
    for proof in proofs:
        if proof.name == "Step.v":
            data = combined_step(proof, model)
            included.add("Lifted")
        else:
            data = read(proof)
        if proof.name in {"Effects.v", "Step.v"}:
            # Later Base imports also bring Prompt_monad.event into scope.
            # Give the inlined Effects.event and its uses a unique name.
            data = TOKEN.sub(lambda m: "k03_event" if m[0] == "event" else m[0], data)
        for line in data.splitlines(keepends=True):
            local = re.fullmatch(r"From (?:Riscv|K03) Require Import ([\w ]+)\.\n?", line)
            if local:
                if missing := set(local[1].split()) - included:
                    raise SystemExit(f"{proof}: missing imports {missing}")
                if "rv64d_types" in local[1].split():
                    parts.append("Import rv64d_types (Read_plain).\n")
            elif line.startswith("Print Assumptions "):
                reports.append(line.strip())
            else:
                parts.append(re.sub(r"(?:From \w+ )?Require Import ([\w. ]+?)\.(?=\s|$)",
                                    load_library, line))
        parts.append("\n")
        included.add(proof.stem)
    parts.insert(1, "".join(dict.fromkeys(libraries)))
    if len(reports) != 108 or len(set(reports)) != len(reports):
        raise ValueError("unexpected or duplicate assumption reports")
    parts.extend(["End K03Externals.\n", "Set Printing Depth 10000.\n"])
    parts.extend(f"About {name}.\n" for name in ABOUT)
    parts.append("\n".join(reports) + "\n")

    # These closed inhabitants play no part in the model or its proofs.
    for name, signature in externals:
        parts.append(f"Definition witness_{name} {signature}.\n{WITNESS}")
        parts.append(f"Print Assumptions witness_{name}.\n")

    output.mkdir(mode=0o700)
    for filename in ("rv64d_types.vo", "riscv_extras.vo"):
        data = (model_dir / filename).read_bytes()
        (output / filename).write_bytes(data)
        print(sha256(data).hexdigest(), filename)
    data = "".join(parts).encode()
    (output / "Universal.v").write_bytes(data)
    print(sha256(data).hexdigest(), "Universal.v")
    print(f"{len(externals)} externals and witnesses, {len(reports)} model and proof reports")


if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit("usage: k03_externs.py MODEL_DIR NEW_OUTPUT PROOF.v ...")
    generate(*(Path(p) for p in sys.argv[1:]))
