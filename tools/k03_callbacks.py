"""Generate the supplemental K0.3 callback proofs in a fresh direct trial.

This is a trusted, format-specific text mapping of the pinned elaborated model.
Rocq erases pure wildcard lets. Before that happens, reconstruct each original
definition from its markers, including guards, arguments and continuations.
"""

from pathlib import Path
import re


# Dependency order. Branches unrelated to these twelve definitions continue
# to reference the original model. The run proofs cover the two linked words.
NAMES = ("wX", "wX_bits", "tick_pc", "update_mip", "mem_read_priv_meta",
         "mem_read", "execute_ITYPE", "execute", "fetch_bytes", "fetch",
         "run_hart_active", "try_step")

HEADER = """
Inductive Call : Type :=
| CsrOut (n : mword 12) (v : mword 64)
| ReadOut (priv : Privilege) (access : MemoryAccessType mem_payload)
          (a : mword 64) (n : Z) (v : mword (8*n))
| BadRead (a : mword 64) (e : mword 6)
| FetchOut {n : Z} (a : mword 64) (w : mword n)
| IntegerOut (reg : regidx) (v : mword 64)
| PcOut (a : mword 64)
| RetireOut (u : unit).
Module Lift.
Section Param.
Variable mark : option Call -> M unit.
"""

FOOTER = """
End Param.
End Lift.
Definition silent (_ : option Call) : M unit := returnM tt.
"""


def payload(expr):
    for callback, constructor in {
        "xreg_write_callback": "IntegerOut", "pc_write_callback": "PcOut",
        "csr_write_callback": "CsrOut", "mem_read_callback": "ReadOut",
        "mem_exception_callback": "BadRead", "fetch_callback": "FetchOut",
        "instret_callback": "RetireOut",
    }.items():
        expr = expr.replace(callback, constructor)
    if expr.startswith("(if "):
        return expr.replace(" then ", " then Some (").replace("else tt)", ") else None)")
    return "(Some (" + expr + "))"


def lift(name, definition):
    def returned(m):
        return f"(mark {payload(m[1])} >> {m[0]})"

    def wildcard(m):
        if "_callback" not in m[1]:
            return m[0]
        prefix = "liftR " if name == "run_hart_active" else ""
        return f"{prefix}(mark {payload(m[1])}) >>"

    if name in ("wX", "tick_pc", "update_mip"):
        return re.sub(r"returnM \(((?:\(if neq_int [^;]*?else tt\)|"
                      r"\((?:pc_write_callback|csr_write_callback)[^\n]+?\)))\)(?=[.\n])",
                      returned, definition)
    return re.sub(r"let '\(_\) :=\s+((?:match result' with.*?end|[^\n]*?))\s+: unit in",
                  wildcard, definition, flags=re.S)


# Independently recognise the marker syntax. Restore the exact whitespace of
# discarded lets. For a returned call, check the retained copy as well. Never
# recover an operand from the original or that copy instead of the marker.
MARKER = re.compile(
    r"(?P<fetch>liftR \(mark \(Some \(\(FetchOut (?P<args>[^\n]+?)\)\)\)\) >>)"
    r"|\(mark \(if (?P<guard>[^\n]+?) then Some \(RetireOut (?P<unit>[^\n]+?)\) else None\)\) >>"
    r"|\(mark \(Some \((?P<match>match result' with.*?end)\)\)\) >>"
    r"|\(mark (?P<call>\(if [^;]*?\) else None\)|\(Some \(\((?:PcOut|CsrOut) [^\n]+?\)\)\))"
    r" >> (?P<ret>returnM \([^;]*?\))\)(?=[.\n])", re.S)


def recover(m):
    if m["fetch"]:
        return f"let '(_) := (fetch_callback {m['args']})  : unit in"
    if m["guard"]:
        return f"let '(_) := (if {m['guard']} then instret_callback {m['unit']}else tt)  : unit in"
    if m["match"]:
        body = m["match"].replace("ReadOut ", "mem_read_callback ")
        body = body.replace("BadRead ", "mem_exception_callback ")
        return f"let '(_) :=\n     {body}\n      : unit in"
    expr = m["call"]
    if expr.startswith("(if "):
        expr = expr.replace(" then Some (IntegerOut ", " then xreg_write_callback ")
        expr = expr.replace(") else None)", "else tt)")
    else:
        expr = expr[len("(Some ("):-2]
        expr = expr.replace("PcOut ", "pc_write_callback ").replace("CsrOut ", "csr_write_callback ")
    original = f"returnM ({expr})"
    if original != m["ret"]:
        raise ValueError("returned callback and marker disagree")
    return original


def compare(name, original, lifted):
    # An untouched callback outside any marker could otherwise round-trip.
    remaining = MARKER.sub("", lifted)
    if "_callback" in remaining or "mark " in remaining or MARKER.sub(recover, lifted) != original:
        raise ValueError(f"callback correspondence mismatch in {name}")


def instrument(source):
    header = source[:source.index("Definition __id")].replace(
        "Import Defs.", "From Riscv Require Import rv64d.\nImport Defs.")
    bodies = []
    proofs = []
    for i, name in enumerate(NAMES):
        definition, = re.findall(rf"^Definition {name}\b.*?\.\n\n", source, re.M | re.S)
        lifted = lift(name, definition)
        compare(name, definition, lifted)
        bodies.append(lifted)
        rewrites = "".join(f"rewrite erase_{dep}. " for dep in NAMES[:i]
                           if re.search(rf"\b{dep}\b", definition))
        proofs.append(f"Theorem erase_{name} : Lift.{name} silent = rv64d.{name}.\n"
                      f"Proof. unfold Lift.{name}. {rewrites}reflexivity. Qed.\n"
                      f"Print Assumptions erase_{name}.\n")
    return header + HEADER + "".join(bodies) + FOOTER + "".join(proofs)


def replay(step, callbacks):
    # Reuse the complete unmodified Step prefix up to and including both
    # retirements. Compile the whole Step separately for its fixed x5 check.
    prefix, tail = step.split("Definition witness_x5 ")
    if "Theorem witness_retired " not in prefix or not prefix.rstrip().endswith("Qed."):
        raise ValueError("missing witness_retired proof")
    reports = re.findall(r"^Print Assumptions \w+\.$", tail, re.M)
    if reports[-1] != "Print Assumptions first_instruction_exact.":
        raise ValueError("missing postcondition report")
    return prefix + "\n".join(reports[:-1]) + "\n\n" + callbacks


if __name__ == "__main__":
    source = Path("build/model/rv64d.v").read_text()
    proof = Path("proof/k03")
    build = Path("build/k03")
    with (build / "Lifted.v").open("x") as out:
        out.write(instrument(source))
    print("Recovered all 12 original definitions from the lifted source.")
    with (build / "Replay.v").open("x") as out:
        out.write(replay((proof / "Step.v").read_text(), (proof / "Callbacks.v").read_text()))
