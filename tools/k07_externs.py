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


def extend(universal, sources, prior, modules, exports, plain="Read_plain"):
    """Add modules to the flattened proofs, before the Section closes, and report each of their lemmas."""
    body, after = universal.split("End K05Externals.\n")
    exported, witnesses = after.split("Definition witness_", 1)
    included = {"rv64d_types", "rv64d", *prior}
    parts, names, libraries = [], [], []
    for name in modules:
        names.extend(k05.reports(sources[name]))
        parts.extend(k06.flatten(name, sources[name], included, body, libraries, plain))
        included.add(name)
    require(len(names) == len(set(names)), "duplicate assumption reports")
    loads = "".join(dict.fromkeys(libraries))
    parts.insert(0, body.replace("Section K05Externals.", loads + "Section K05Externals."))
    parts.extend(["End K05Externals.\n", exported])
    parts.extend(f"About {name}.\n" for name in (*exports, *names))
    parts.extend(f"Print Assumptions {name}.\n" for name in names)
    parts.append("Definition witness_" + witnesses)
    return "".join(parts)


def restate(name, source, externals, bound):
    """Restate the fixed obligations over the union of the arguments they need, in model order."""
    # As in K0.6, reach the obligations only after all preceding reports have
    # closed. Rebind arbitrary arguments, never the inhabitants in Universal.
    theorems, reports = source[source.index("Theorem "):].split("Print Assumptions ", 1)
    control = ["From Stdlib Require Import ZArith List.\nFrom stdpp Require Import bitvector.definitions.\n",
               "Require Import SailStdpp.Base.\nFrom Riscv Require Import rv64d_types Universal.\n",
               f"Import ListNotations.\nOpen Scope Z.\nSection {name}.\n"]
    needed = set().union(*bound.values())
    control.extend(f"Variable {key} {signature}.\n" for key, signature in externals.items() if key in needed)
    control.extend(f"Definition {key} := @Universal.{key}\n  {' '.join(taken)}.\n"
                   for key, taken in bound.items() if taken)
    control.extend([theorems, f"End {name}.\nSet Printing Depth 10000.\n"])
    control.extend(f"About {key}.\n" for key in k05.reports(source))
    control.append("Print Assumptions " + reports)
    return "".join(control)


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    externals = k05.inventory(model)
    require(tuple(sources) == (*PRIOR, *MODULES, "Resumed"), "import order")
    prior = k06.generate(model, {name: sources[name] for name in PRIOR})
    return prior | {
        "Universal": extend(prior["Universal"], sources, set(PRIOR) - {"Check", "Required"}, MODULES, EXPORTS[1:]),
        "UniversalResumed": restate("Resumed", sources["Resumed"], externals, bindings(externals))}
