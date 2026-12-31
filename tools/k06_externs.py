"""Extend K0.5's flattened model and proofs with K0.6 over the same typed externals."""

import re

from k03_verify import UNUSED, require
import k05_externs as k05

MODULES = ("Bytes", "Replies", "Trap")
# Definitions in the fixed obligations. All reported theorems are exported too.
EXPORTS = ("exec", "profile_regs", "Placed", "linked_word", "three_calls")


def bindings(externals):
    """The externals each name used by Required.v takes, in the model's order."""
    active = [name for name in externals if name not in UNUSED]
    # A tactic also left this unused external in the proof of linked_entry.
    entry = [name for name in externals if name not in UNUSED - {"plat_term_read"}]
    return {**dict.fromkeys(EXPORTS, []), "three_calls": active, "linked_entry": entry}


def flatten(name, source, included, body, libraries=None, plain="Read_plain"):
    """One module as part of the open Section. Its reports wait until the Section closes."""
    parts = []
    for line in source.splitlines(keepends=True):
        local = re.fullmatch(r"From (?:Riscv|K\d+) Require Import ([\w ]+)\.\n", line)
        library = re.fullmatch(r"((?:From \w+ )?Require) (Import [\w. ]+\.\n)", line)
        if local:
            imports = local[1].split()
            require(set(imports) <= included, f"{name}: missing imports")
            if "rv64d_types" in imports:
                parts.append(f"Import rv64d_types ({plain}).\n")
        elif library:
            load = library[1] + library[2].removeprefix("Import")
            if load not in body:
                require(libraries is not None, f"{name}: new library")
                libraries.append(load)
            parts.append(library[2])
        elif not line.startswith("Print Assumptions "):
            parts.append(line)
    return [*parts, "\n"]


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    externals = k05.inventory(model)
    require(tuple(sources) == (*k05.MODULES, *MODULES, "Required"), "import order")
    prior = k05.generate(model, {name: sources[name] for name in k05.MODULES})
    body, after = prior["Universal"].split("End K05Externals.\n")
    parts, names = [body], [name for key in k05.MODULES[:-1] for name in k05.reports(sources[key])]
    included = {"rv64d_types", "rv64d", *k05.MODULES[:-1]}
    for name in MODULES:
        names.extend(k05.reports(sources[name]))
        parts.extend(flatten(name, sources[name], included, body))
        included.add(name)
    require(len(names) == len(set(names)), "duplicate assumption reports")
    parts.append("End K05Externals.\nSet Printing Depth 10000.\n")
    parts.extend(f"About {name}.\n" for name in (*EXPORTS, *names))
    parts.extend(f"Print Assumptions {name}.\n" for name in names)
    # K0.5's separate inhabitants, constructed after the model and proofs close.
    parts.append(after[after.index("Definition witness_"):])

    # As in K0.5, reach the obligations only after all preceding reports have
    # closed. Rebind arbitrary arguments, never the inhabitants above.
    bound = bindings(externals)
    required = sources["Required"]
    theorems, reports = required[required.index("Theorem "):].split("Print Assumptions ", 1)
    control = ["From stdpp Require Import bitvector.definitions.\nRequire Import SailStdpp.Base.\n",
               "From Riscv Require Import rv64d_types Universal.\n",
               "Open Scope Z.\nSection Required.\n"]
    control.extend(f"Variable {name} {externals[name]}.\n" for name in bound["linked_entry"])
    control.extend(f"Definition {name} := @Universal.{name}\n  {' '.join(taken)}.\n"
                   for name, taken in bound.items() if taken)
    control.extend([theorems, "End Required.\nSet Printing Depth 10000.\n"])
    control.extend(f"About {name}.\n" for name in k05.reports(required))
    control.append("Print Assumptions " + reports)
    return prior | {"Universal": "".join(parts), "UniversalRequired": "".join(control)}
