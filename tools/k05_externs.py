"""Flatten the pinned Sail model and the K0.5 proofs over typed externals."""

from hashlib import sha256
import re

from k03_externs import MODEL, WITNESS
from k03_verify import UNUSED, require

MODULES = ("Config", "Linked", "Effects", "Fixture", "Entry", "Check")
EXPORTS = ("try_step", "two_steps", "witness_retired", "actual_second_privilege")
CHECK = """From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Entry.
Theorem user_mode_required : forall p, actual_second_privilege machine_return p = Some User.
Proof.
  intro p. destruct p; vm_compute; reflexivity.
Qed.
Print Assumptions user_mode_required.
Check user_mode_required.
"""


def inventory(model):
    require(sha256(model).hexdigest() == MODEL, "unexpected repaired model")
    externals = re.findall(r"^Axiom (\w+) (:[^.]*)\.", model.decode(), re.M)
    require(len(externals) == len(dict(externals)) == 83 and UNUSED <= dict(externals).keys(),
            "model external inventory")
    return dict(externals)


def reports(source):
    return re.findall(r"^Print Assumptions (\w+)\.$", source, re.M)


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    externals = inventory(model)
    require(tuple(sources) == MODULES and sources["Check"] == CHECK, "fixed user assertion or import order")
    prefix, body = model.decode().split("Axiom ", 1)
    # As in K0.3, make exported unfolding hints local within the section.
    body = body.replace("#[export] Hint Unfold ", "#[local] Hint Unfold ")
    parts = [prefix, "Section K05Externals.\nVariable ", body.replace("Axiom ", "Variable ")]
    libraries, names = [], []
    included = {"rv64d_types", "rv64d"}

    def load(match):
        libraries.append(match[0].replace("Require Import", "Require") + "\n")
        return "Import " + match[1] + "."

    for name in MODULES[:-1]:
        source = sources[name]
        names.extend(reports(source))
        for line in source.splitlines(keepends=True):
            local = re.fullmatch(r"From (?:Riscv|K05) Require Import ([\w ]+)\.\n?", line)
            if local:
                imports = local[1].split()
                require(set(imports) <= included, f"{name}: missing imports")
                if "rv64d_types" in imports:
                    parts.append("Import rv64d_types (Read_plain).\n")
            elif not line.startswith("Print Assumptions "):
                parts.append(re.sub(r"(?:From \w+ )?Require Import ([\w. ]+?)\.(?=\s|$)", load, line))
        parts.append("\n")
        included.add(name)
    require(len(names) == len(set(names)), "duplicate assumption reports")
    parts.insert(1, "".join(dict.fromkeys(libraries)))
    parts.append("End K05Externals.\nSet Printing Depth 10000.\n")
    parts.extend(f"About {name}.\n" for name in EXPORTS)
    parts.extend(f"Print Assumptions {name}.\n" for name in names)
    # Construct separate inhabitants only after the model and proofs close.
    for name, signature in externals.items():
        parts.append(f"Definition witness_{name} {signature}.\n{WITNESS}")
        parts.append(f"Print Assumptions witness_{name}.\n")

    # Both the clean and changed builds must finish all preceding proofs
    # and closed reports before testing User at the second fetch. Rebind the
    # same arbitrary arguments, never the inhabitants constructed above.
    arguments = [name for name in externals if name not in UNUSED]
    control = ["Require Import SailStdpp.Base.\nFrom Riscv Require Import rv64d_types Universal.\n",
               "Open Scope Z.\nSection Required.\n"]
    control.extend(f"Variable {name} {externals[name]}.\n" for name in arguments)
    control.append("Definition actual_second_privilege := @Universal.actual_second_privilege\n  "
                   + " ".join(arguments) + ".\n")
    theorem = CHECK[CHECK.index("Theorem "):]
    control.extend([theorem[:theorem.index("Print Assumptions")], "End Required.\n",
                    "Set Printing Depth 10000.\nAbout user_mode_required.\n",
                    theorem[theorem.index("Print Assumptions"):]])
    return {"Universal": "".join(parts), "UniversalCheck": "".join(control)}
