"""Extend K0.7's flattened model and proofs with K0.9 over the same typed externals."""

import re

from k03_verify import require
import k05_externs as k05
import k07_externs as k07

PRIOR = (*k07.PRIOR, *k07.MODULES, "Resumed")
MODULES = ("LoadFiles", "Loads", "Access", "Fault", "Program", "Window")
# Definitions in the fixed obligations. All reported theorems are exported too.
EXPORTS = ("serve_run", "start_off", "load_data", "linked_loads", "Backs", "word_of", "file_loads", "file_stop", "file_x10")


def bindings(externals):
    """The externals each name used by Denied.v takes, in the model's order."""
    prior = k07.bindings(externals)
    return {**dict.fromkeys(EXPORTS, []), "calls": prior["calls"], "linked_load": prior["linked_resume"]}


def gather(source):
    """Replace the report of each lemma by one report of a term that uses them all.

    Print Assumptions follows everything a term uses, so the one answer covers every lemma in it."""
    body, after = source.split("End K05Externals.\n")
    exported, witnesses = after.split("Definition witness_", 1)
    uses = ";\n  ".join(f"existT _ (@{name})" for name in k05.reports(exported))
    exported = re.sub(r"^Print Assumptions \w+\.\n", "", exported, flags=re.M)
    return (f"{body}End K05Externals.\n{exported}Definition every_proof : list {{T : Type & T}} := [\n  {uses}].\n"
            f"Print Assumptions every_proof.\nDefinition witness_{witnesses}")


def combine(model, sources):
    """The exact sources, with a separate report for each lemma."""
    externals = k05.inventory(model)
    require(tuple(sources) == (*PRIOR, *MODULES, "Denied"), "import order")
    prior = k07.generate(model, {name: sources[name] for name in PRIOR})
    included = set(PRIOR) - {"Check", "Required", "Resumed"}
    return prior | {
        "Universal": k07.extend(prior["Universal"], sources, included, MODULES, EXPORTS),
        "UniversalDenied": k07.restate("Denied", sources["Denied"], externals, bindings(externals), "linked_load")}


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    result = combine(model, sources)
    return result | {"Universal": gather(result["Universal"])}
