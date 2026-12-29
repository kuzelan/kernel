"""The checkpoints of stage K1. From the checkout root: python3 -I -B tools/k1_verify.py CACHE LEAN STORE [--phase NAME].

Every trial runs tools/proofs.py, which audits the proofs and checks the rejection that a control has to cause. This
file checks what one trial cannot see: the pinned inputs, the trial records and the differences between the trials.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import ROOT, digest, require, snapshot, trial
from dev_handoff import candidate
import k03_pins
import k1_rocq
import k12_verify

SPECIFICATION = {"docs/k1-regions.md": "539918d8834dbdbe073f9184a7c26fafc48e803f44436f6b8e457c5dee0ad9c0"}
# Each phase is one trial, with its step and kind. A mutation has the name of its control.
PHASES = {"proof": ("K1.3", "proof"), "unchecked": ("K1.1", "mutation"), "empty": ("K1.2", "mutation"),
          "wrap": ("K1.2", "mutation"), "touching": ("K1.3", "mutation"), "overlap": ("K1.3", "mutation"),
          "alias": ("K1.3", "mutation"), "match": ("K0.11", "mutation"), "width": ("K0.12", "mutation"),
          "vector": ("K0.12", "mutation"), "restore": ("K1.3", "restore")}
# The proofs that a control changes and Rocq still accepts. A control of K1 has none.
REACHED = {"match": ("Shared", "Handoff"), **k12_verify.REACHED}
# A definition or theorem, the constructor of a record and its fields.
DECLARED = re.compile(r"^(?:Theorem|Lemma|Definition|Fixpoint|Inductive|Record|Class|Ltac)\s+(\w+)|:= (\w+)(?= \{)|"
                      r"[{;]\s*(\w+) :\s", re.M)


def declared(text):
    return {name for found in DECLARED.findall(text) for name in found if name}


def check_names(own, others):
    """The recheck at the end of the stage puts all machine proofs in one file, so K1 may not use a name again."""
    taken = set().union(*map(declared, others))
    for text in own:
        require(not declared(text) & taken, f"used before: {sorted(declared(text) & taken)}")
        taken |= declared(text)


def preflight(cache, lean):
    inputs = k12_verify.preflight(cache, lean)
    for name, pin in SPECIFICATION.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)
    model = cache / k03_pins.CHECKED
    check_names([Path(f"proof/k1/{name}.v").read_text() for name in k1_rocq.THEOREMS],
                [path.read_text() for path in (*Path("proof").glob("k[01]?/*.v"), *model.glob("*.v"))])
    return inputs


def run_phase(name, tools, inputs):
    step, kind = PHASES[name]
    control = ["--control", name] if kind == "mutation" else []
    status, run = trial(ROOT, step, kind, ["--", sys.executable, "-I", "-B", "tools/proofs.py", *tools, *control])
    record, output = json.loads((run / "trial.json").read_text()), (run / "output.log").read_text()
    require(status == bool(control), f"{name}: exit {status}")
    require(record["inputs"] == json.loads(json.dumps(inputs)), f"{name}: other inputs")
    result = output.splitlines()[-2:]
    require(re.fullmatch(r"\d+ loaded, \d+ compiled: .+\n\d+ assumption reports as expected in .+", "\n".join(result)),
            f"{name}: did not reach the end")
    print(*result, sep="\n", flush=True)
    return dict(run=run.name, exit=status, record_sha256=digest(run / "trial.json"), log_sha256=record["log_sha256"],
                result=result, proofs=dict(re.findall(r"^proof (\w+) (\w+ \w+)$", output, re.M)))


def compare(proofs):
    """proofs has the key and object of each accepted proof, by phase. A control may change only what it reaches."""
    require(proofs["restore"] == proofs["proof"], "the restoration has other proofs")
    for name in proofs.keys() - {"proof", "restore"}:
        changed = {proof for proof, found in proofs[name].items() if found != proofs["proof"][proof]}
        require(changed == set(REACHED.get(name, ())), f"{name} changed {sorted(changed)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for tool in ("cache", "lean", "store"):
        parser.add_argument(tool, type=Path)
    parser.add_argument("--phase", choices=PHASES, help="run this one trial, without any other check")
    args = parser.parse_args()
    os.umask(0o077)
    tools = [str(args.cache), str(args.lean), str(args.store)]
    inputs = preflight(args.cache, args.lean)
    print(f"candidate {candidate(inputs)} ({len(inputs)} files)", flush=True)
    if args.phase:
        run_phase(args.phase, tools, inputs)
        print(f"One {args.phase} trial matched. This is not the full run.")
        return
    trials = {name: run_phase(name, tools, inputs) for name in PHASES}
    compare({name: found["proofs"] for name, found in trials.items()})
    archive = Path(tempfile.mkdtemp(prefix="verify-k1-", dir=ROOT / ".evidence"))
    with (archive / "check.log").open("w") as log:
        subprocess.run(["./dev", "check"], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)
    require(snapshot(ROOT) == inputs, "candidate changed during verification")
    summary = archive / "summary.json"
    summary.write_text(json.dumps(dict(candidate_sha256=candidate(inputs), specification=SPECIFICATION, trials=trials,
                                       check_sha256=digest(archive / "check.log")), indent=2) + "\n")
    print("All trials, their comparison and ./dev check matched.")
    print(summary, digest(summary))


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K1 verification failed: {type(exc).__name__}: {exc}")
