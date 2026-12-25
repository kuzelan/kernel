"""Check the explicit pre-erasure hook frontier in the pinned K0.3 model.

Run after k03_callbacks.py. Guard.v is a fragment for the start of Replay.v.
The source scanner, .glob format and marker mapping are trusted. Rocq checks
closure of the emitted graph, silent erasure and the full guarded execution.
"""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import runpy


MODEL = "f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729"
GLOB = "5753c88e70ad2481f8eb056bef9b4f2028dfe0e254f8172d42d04643ecb95898"
DECL = re.compile(r"^(?:Definition|Fixpoint|with|Axiom) ([\w']+)", re.M)
TOKEN = re.compile(r'"[^"]*"|\(\*.*?\*\)|[a-zA-Z_][\w\']*', re.S)
ANN = "sail_instr_announce"
PERMISSION = "is_CSR_accessible"
EXTRA = {"translateAddr", "translate_vs_stage", "match_icount_triggers",
         "match_memory_trigger_before", "find_highest_priority_pending_trigger"}
BARRIER = "guard_tag GBarrier >> "
TRIGGER = "returnM ((trigger_match_callback (i)))"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def graph_of(source, glob):
    """Conservative lexical graph. Include even ambiguous local occurrences."""
    lines = glob.splitlines()
    check(lines[:2] == ["DIGEST 71c3035b4ea9bb67b7b580f7f432a567", "FRiscv.rv64d"],
          "wrong .glob identity")
    declarations = {m.start(1): m[1] for m in DECL.finditer(source)}
    names = set(declarations.values())
    check(len(names) == len(declarations) == 5184, "wrong declaration set")
    graph = {name: [] for name in declarations.values()}
    lexical = {}
    for token in TOKEN.finditer(source):
        pos, name = token.start(), token[0]
        if pos in declarations:
            host = name
        elif name in names:
            lexical[pos] = name
            graph[host].append(name)
        elif name.endswith("_callback"):
            raise ValueError(f"unknown hook {name} at {pos}")

    # .glob repeats some source positions and misses recursive references.
    # Demand all resolved local references in the *larger* lexical graph,
    # and exact position equality for hooks including the discarded lets.
    declared, resolved = {}, {}
    records = 0
    for line in lines[2:]:
        if line.startswith(("def ", "ax ")):
            _, bounds, _, name = line.split()
            table = declared
        elif line.startswith("R") and " Riscv.rv64d " in line:
            bounds, _, _, name, kind = line.split()
            if kind == "var":
                continue
            check(kind in ("def", "prfax"), line)
            bounds, name = bounds[1:], name.split(":")[0]
            records += name.endswith("_callback")
            table = resolved
        else:
            continue
        start, end = map(int, bounds.split(":"))
        check(source[start:end+1] == name == table.setdefault(start, name), line)
    check(declared == declarations and resolved.items() <= lexical.items(), "missing model reference")
    hooks = {n for n in names if n.endswith("_callback")} | {ANN, PERMISSION}
    check({a for a, n in lexical.items() if n in hooks} ==
          {a for a, n in resolved.items() if n in hooks}, "unresolved hook occurrence")
    sites = [h for h, edges in graph.items() for n in edges if n.endswith("_callback")]
    check((len(hooks), records, len(sites), len(set(sites))) == (29, 143, 119, 52),
          "wrong callback inventory")
    print(f"{len(graph)} declarations, {len(resolved)} distinct .glob references, "
          f"{len(lexical)} lexical edges. 27 callbacks, 143 records, 119 sites in 52 hosts.")
    check(list(lexical.values()).count(PERMISSION) == 5, "missing CSR permission site")
    return graph, hooks


def partition(graph, hooks, opened):
    bearing = set(hooks)
    while True:
        parents = {host for host, edges in graph.items() if not bearing.isdisjoint(edges)}
        if parents <= bearing:
            break
        bearing.update(parents)
    check(opened <= bearing - hooks, "unexpected guarded definition")
    # Mark the existing callback sites and both internal announcements.
    # Guard the trigger callback inside the disabled icount loop itself.
    observe = hooks - {"trigger_match_callback", PERMISSION}
    blocked = bearing - opened - observe
    rows = {}
    for name, refs in graph.items():
        if name in opened:
            rows[name] = ([n for n in refs if n not in observe | blocked],
                          [n for n in refs if n in observe],
                          [n for n in refs if n in blocked])
        else:
            rows[name] = (refs, [], [])
    return rows, bearing - opened


HEADER = """
Inductive GuardCall : Type :=
| GCalled (e : option Call)
| GAnnounce {n : Z} (w : mword n)
| GBarrier.
Section GuardInstrumentation.
Import Defs.
Local Open Scope string.
Local Open Scope bool.
Local Open Scope Z.
Variable guard_tag : GuardCall -> M unit.
Definition guard_mark (e : option Call) : M unit :=
  guard_tag (GCalled e).
"""
FOOTER = """
End GuardInstrumentation.
Definition guard_silent (_ : GuardCall) : M unit := Ret tt.
"""


def guard_body(name, original, row, opened, callbacks):
    plain, observed, gates = row
    lifted = original
    if name in callbacks["NAMES"]:
        lifted = callbacks["lift"](name, original)
        callbacks["compare"](name, original, lifted)
    check(Counter(m[0] for m in TOKEN.finditer(original)
                  if m[0].endswith("_callback") or m[0] == ANN) ==
          Counter(observed + [n for n in gates if n == "trigger_match_callback"]),
          f"unmapped hook in {name}")

    # Insert a barrier before each whole monadic application. The trigger
    # callback is pure and needs its barrier outside the enclosing returnM.
    barrier_names = set(gates) - {"trigger_match_callback"}
    expected = Counter([name] + [n for n in plain if n in opened] +
                       [n for n in gates if n in barrier_names])
    def rewrite(m):
        n = m[0]
        if n in barrier_names:
            check(lifted[m.start()-1] == "(", f"not a complete call in {name}")
            expected[n] -= 1
            return BARRIER + n
        if n in opened:
            expected[n] -= 1
            return "guarded_" + n
        return "guard_mark" if n == "mark" else n

    body = TOKEN.sub(rewrite, lifted)
    check(not any(expected.values()), f"wrong reference counts in {name}")
    body = body.replace(TRIGGER, BARRIER + TRIGGER)
    body = re.sub(r"let '\(_\) := \(sail_instr_announce \(([hw])\)\)  : unit in",
                  r"liftR (guard_tag (GAnnounce (\1))) >>", body)
    check(body.count(BARRIER) == len(gates) and body.count("GAnnounce ") == observed.count(ANN)
          and ANN not in body, f"unguarded occurrence in {name}")

    # Reverse the extra changes before using the existing marker inverse.
    recovered = body.replace(BARRIER, "").replace("guarded_", "").replace("guard_mark", "mark")
    recovered = re.sub(r"liftR \(guard_tag \(GAnnounce \(([hw])\)\)\) >>",
                       r"let '(_) := (sail_instr_announce (\1))  : unit in", recovered)
    check(recovered == lifted, f"guard reconstruction failed in {name}")
    return body


def certificate(rows, hidden, hooks):
    # Stable identifiers with one interval for the closed set and a
    # disjoint interval for the hooks. Keep every reference and repetition.
    ids = {n: i for i, n in enumerate(sorted(rows, key=lambda n: (n in hidden, n in hooks, n)))}
    def vector(names):
        return "[" + ";".join(str(ids[n]) for n in names) + "]"

    entries = []
    for name, (plain, observed, gates) in rows.items():
        entries.append(f"  (* {name} *) ({ids[name]},{vector(plain)},{vector(observed)},"
                       f"{vector(gates)})")
    # Keep list notation shallow for the parser.
    blocks = ["[\n" + ";\n".join(entries[i:i+64]) + "\n]" for i in range(0, len(entries), 64)]
    return f"""
Section HookGraph.
Local Open Scope N_scope.
Definition hook_entry : N := {ids['try_step']}.
Definition csr_permission_id : N := {ids[PERMISSION]}.
Definition hook_limit : N := {len(ids)-len(hidden)}.
Definition hook_names : list N := {vector(sorted(hooks))}.
Definition hook_rows : list (N * list N * list N * list N) :=
  List.concat [
""" + ";\n".join(blocks) + "\n].\nEnd HookGraph.\n"


def generate(source, glob, callbacks):
    graph, hooks = graph_of(source, glob)
    opened = set(callbacks["NAMES"]) | EXTRA
    rows, hidden = partition(graph, hooks, opened)
    bodies, proofs, seen = [], [], []
    for name in graph:
        if name not in opened:
            continue
        original, = re.findall(rf"^Definition {name}\b.*?\.\n\n", source, re.M | re.S)
        bodies.append(guard_body(name, original, rows[name], opened, callbacks))
        rewrites = "".join(f"rewrite erase_guarded_{n}. " for n in seen if n in graph[name])
        proofs.append(f"Theorem erase_guarded_{name} : guarded_{name} guard_silent = rv64d.{name}.\n"
                      f"Proof. unfold guarded_{name}. {rewrites}reflexivity. Qed.\n"
                      f"Check erase_guarded_{name}.\nPrint Assumptions erase_guarded_{name}.\n")
        seen.append(name)
        print(name, "observed", rows[name][1], "barriers", len(rows[name][2]))
    counts = len(seen), sum(len(r[1]) for r in rows.values()), sum(len(r[2]) for r in rows.values())
    check(counts == (17, 10, 303), f"unexpected frontier {counts}")
    print("Recovered all 17 originals, 10 marked occurrences, 303 guarded occurrences.")
    return HEADER + "".join(bodies) + FOOTER + "".join(proofs) + certificate(rows, hidden, hooks)


if __name__ == "__main__":
    model, build = Path("build/model"), Path("build/k03")
    source = (model / "rv64d.v").read_bytes()
    glob = (model / "rv64d.glob").read_bytes()
    check(sha256(source).hexdigest() == MODEL and sha256(glob).hexdigest() == GLOB,
          "wrong generated model or .glob")
    text = generate(source.decode("ascii"), glob.decode(), runpy.run_path("tools/k03_callbacks.py"))
    with (build / "Guard.v").open("x") as out:
        out.write(text)
    replay = build / "Replay.v"
    # Insert definitions before the proof introduces its own name "bits".
    imports, rest = replay.read_text().split("Definition rd_ev ")
    replay.write_text(imports + "From K03 Require Import Lifted.\n" + text +
                      "Local Open Scope list_scope.\nDefinition rd_ev " + rest + Path("proof/k03/Coverage.v").read_text())
