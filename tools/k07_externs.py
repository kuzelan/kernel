"""Extend K0.6's flattened model and proofs with K0.7 and K0.8 over the same typed externals."""

from k03_verify import require
import k05_externs as k05
import k06_externs as k06

PRIOR = (*k05.MODULES, *k06.MODULES, "Required")
MODULES = ("Files", "Steps", "Round", "Decode", "Certified")
# Definitions in the fixed obligations. All reported theorems are exported too.
EXPORTS = ("exec", "start", "Holds", "linked", "word_at", "calls")


def bindings(externals):
    """The externals each name used by Resumed.v takes, in the model's order."""
    prior = k06.bindings(externals)
    return {**dict.fromkeys(EXPORTS, []), "calls": prior["three_calls"], "linked_resume": prior["linked_entry"]}


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    externals = k05.inventory(model)
    require(tuple(sources) == (*PRIOR, *MODULES, "Resumed"), "import order")
    prior = k06.generate(model, {name: sources[name] for name in PRIOR})
    body, after = prior["Universal"].split("End K05Externals.\n")
    exported, witnesses = after.split("Definition witness_", 1)
    included = {"rv64d_types", "rv64d", *PRIOR[:-1]} - {"Check"}
    parts, names = [body], []
    for name in MODULES:
        names.extend(k05.reports(sources[name]))
        parts.extend(k06.flatten(name, sources[name], included, body))
        included.add(name)
    require(len(names) == len(set(names)), "duplicate assumption reports")
    parts.extend(["End K05Externals.\n", exported])
    parts.extend(f"About {name}.\n" for name in (*EXPORTS[1:], *names))
    parts.extend(f"Print Assumptions {name}.\n" for name in names)
    parts.append("Definition witness_" + witnesses)

    # As in K0.6, reach the obligations only after all preceding reports have
    # closed. Rebind arbitrary arguments, never the inhabitants above.
    bound = bindings(externals)
    resumed = sources["Resumed"]
    theorems, reports = resumed[resumed.index("Theorem "):].split("Print Assumptions ", 1)
    control = ["From Stdlib Require Import ZArith List.\nFrom stdpp Require Import bitvector.definitions.\n",
               "Require Import SailStdpp.Base.\nFrom Riscv Require Import rv64d_types Universal.\n",
               "Import ListNotations.\nOpen Scope Z.\nSection Resumed.\n"]
    control.extend(f"Variable {name} {externals[name]}.\n" for name in bound["linked_resume"])
    control.extend(f"Definition {name} := @Universal.{name}\n  {' '.join(taken)}.\n"
                   for name, taken in bound.items() if taken)
    control.extend([theorems, "End Resumed.\nSet Printing Depth 10000.\n"])
    control.extend(f"About {name}.\n" for name in k05.reports(resumed))
    control.append("Print Assumptions " + reports)
    return prior | {"Universal": "".join(parts), "UniversalResumed": "".join(control)}
