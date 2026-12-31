"""Extend the flattened model and proofs with K0.12 over the same typed externals."""

from k03_verify import require
import k05_externs as k05
import k07_externs as k07
import k09_externs as k09
import k10_externs as k10

MODULES = ("Alternatives", "Table", "Compare", "Partition", "Supply", "Split", "Guard", "Assembled", "Parts",
           "Registers", "Execute", "OneLoad", "Pair", "Witness")
FIXED = ("Covered", "Matched")
# Definitions in the fixed obligations. All reported theorems are exported too. The record Related is no definition.
# The restated obligation applies it without any external, so it compiles only if Related takes none.
EXPORTS = ("uncovered", "classify", "load_of", "class_of", "vsha", "sew_legal", "Finishes", "observed", "outcome",
           "other_vector")
# Tactics add externals that a proof has no use for. load_pair takes these three beside K0.3's 73.
CAPTURED = ("vtr_mnemonic_backwards", "vtr_mnemonic_backwards_matches", "plat_term_read")
# decodes, which needs none, takes all of load_pair's but these.
SPARED = ("get_16_random_bits", "riscv_f16Lt", "riscv_f16Lt_quiet", "riscv_f16Le", "riscv_f16Le_quiet",
          "riscv_f16Eq", "cancel_reservation", "valid_reservation", "plat_term_read", "plat_term_write")


def bindings(externals, whole):
    """The externals each name used by the fixed files takes, in the model's order."""
    prior = (k10 if whole else k09).bindings(externals)
    active = k09.bindings(externals)["calls"]
    pair = [key for key in externals if key in active or key in CAPTURED]
    return {**prior, **dict.fromkeys(EXPORTS, []), "Finishes": active, "load_pair": pair,
            "decodes": [key for key in pair if key not in SPARED]}


def combine(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras. K0.10 is left out of the controls."""
    externals, whole = k05.inventory(model), "Once" in sources
    later = (*k10.MODULES, "Once") if whole else ()
    require(tuple(sources) == (*k10.PRIOR, *later, *MODULES, *FIXED), "import order")
    result = k09.combine(model, {name: sources[name] for name in k10.PRIOR})
    combined, included = result["Universal"], set(k10.PRIOR) - {"Check", "Required", "Resumed", "Denied"}
    if whole:
        combined = k07.extend(combined, sources, included, k10.MODULES, k10.EXPORTS)
        result["UniversalOnce"] = k07.restate("Once", sources["Once"], externals, k10.bindings(externals))
    combined = k07.extend(combined, sources, included, MODULES, EXPORTS)
    bound = bindings(externals, whole)
    for name, used in zip(FIXED, (("decodes",), ("Finishes", "load_pair"))):
        result["Universal" + name] = k07.restate(name, sources[name], externals, {key: bound[key] for key in used})
    return result | {"Universal": combined}


def generate(model, sources):
    result = combine(model, sources)
    return result | {"Universal": k09.gather(result["Universal"])}
