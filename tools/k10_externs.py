"""Extend K0.9's flattened model and proofs with K0.10 over the same typed externals."""

from k03_verify import require
import k05_externs as k05
import k07_externs as k07
import k09_externs as k09

PRIOR = (*k09.PRIOR, *k09.MODULES, "Denied")
MODULES = ("TimerFiles", "Clock", "Handler", "Track", "Pace", "Timer", "Quiet", "Runs")
# Definitions in the fixed obligations. All reported theorems are exported too.
EXPORTS = ("timer_cause", "final_deadline", "paced", "start_armed", "arrival", "traps_in", "linked_timers",
           "timer_case", "file_traps", "times", "writes")


def bindings(externals):
    """The externals each name used by Once.v takes, in the model's order."""
    prior = k09.bindings(externals)
    return {**dict.fromkeys(("serve_run", "Backs", "word_of", *EXPORTS), []), "paced": prior["calls"],
            "linked_traps": prior["linked_load"]}


def generate(model, sources):
    """Return exact sources. Compile with only rv64d_types and riscv_extras."""
    externals = k05.inventory(model)
    require(tuple(sources) == (*PRIOR, *MODULES, "Once"), "import order")
    prior = k09.combine(model, {name: sources[name] for name in PRIOR})
    included = set(PRIOR) - {"Check", "Required", "Resumed", "Denied"}
    combined = k07.extend(prior["Universal"], sources, included, MODULES, EXPORTS)
    once = k07.restate("Once", sources["Once"], externals, bindings(externals), "linked_traps")
    return prior | {"Universal": k09.gather(combined), "UniversalOnce": once}
