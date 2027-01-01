"""The checkpoints of stage K2. From the checkout root: python3 -I -B tools/k2_verify.py CACHE LEAN STORE.

The full run compiles every proof afresh, checks the controls and restoration, then rechecks the earlier
proofs in one file. Use --phase NAME for one trial.
"""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import ROOT, digest, require, snapshot
from dev_handoff import candidate
import k1_rocq
import k1_verify
import k2_rocq

PINS = {
    **k1_verify.PINS,
    "docs/k2-manifest.md": "407b64caa724b4ceaa1cf972045a1b1548e62a950f3126cc12da5ac21a686c9b",
    "proof/k2/Outline.v": "72cf2f5b4e3d8e75a7a8eb43fcd27dc50565cd322132faaf68adbf66ae87c70b",
    "proof/k2/Writer.v": "0b1cdd7fd00408bc1520cf0979ffe8691012f84bf2b3c64a8e4739651b59c11e",
    "proof/k2/Examples.v": "c456744e343d0dd49b9f57ef3b25125927a0c3124c97eaf7b93ac9b218ea30f9",
    "proof/k2/Parser.v": "f23aa6e75eea6d6e19cdc570fec8895b916abbfa8aaee049e6c840b0613ced03",
    "proof/k2/RoundTrip.v": "d96bddc8d48e0ee6b8b24fdadf47d71a38856586549fae317308c901093337d8",
    "proof/k2/OneImage.v": "6d5d99d089a9a6efece0c32493058c455854e110d882ca4fa7ed4b19d08b0b46",
}
REQUIRED = {*k1_verify.REQUIRED, *PINS, "tools/test_proofs.py", "tools/k2_rocq.py", "tools/test_k2_rocq.py",
            "tools/k2_verify.py", "tools/test_k2_verify.py"}
EARLIER = ("match", "width", "vector", "unchecked", "blind")
PHASES = {
    "proof": ("K2.2", "proof"),
    "whitewash": ("K2.1", "mutation"),
    "overlong": ("K2.2", "mutation"), "zerofill": ("K2.2", "mutation"), "unmeasured": ("K2.2", "mutation"),
    "rerouted": ("K2.2", "mutation"), "overmapped": ("K2.2", "mutation"),
    **{name: k1_verify.PHASES[name] for name in EARLIER},
    "restore": ("K2.2", "restore"),
    "recheck": k1_verify.PHASES["recheck"],
}
NAMES = list(k2_rocq.THEOREMS)
MODULES = {*k1_verify.MODULES, *NAMES}
# K2 follows the shared definitions and K1's checks. Its own controls leave out K1's routines.
ABSENT = {name: (*k1_verify.ABSENT[name], *NAMES) if name == "match" or name in k1_rocq.CONTROLS
          else k1_verify.ABSENT[name] for name in EARLIER}
ABSENT.update({name: (*NAMES[NAMES.index(broken):], *k1_verify.ROUTINES)
               for name, (broken, *_) in k2_rocq.CONTROLS.items()})


def preflight(cache, lean):
    return k1_verify.preflight(cache, lean, required=REQUIRED, pins=PINS,
                               later=[f"proof/k2/{name}.v" for name in NAMES])


def compare(trials):
    k1_verify.compare({name: found["proofs"] for name, found in trials.items() if name != "recheck"},
                      MODULES, ABSENT)
    direct, earlier = (int(trials[name]["result"][1].split()[0]) for name in ("proof", "recheck"))
    closed = sum(len(names.split()) for names in k2_rocq.THEOREMS.values())
    require(direct == earlier + closed,
            f"{direct} direct reports, expected {earlier} in one file plus {closed} closed K2 reports")
    print(f"{direct} direct reports = {earlier} in one file + {closed} closed K2 reports", flush=True)


def full(tools, inputs):
    trials = {name: k1_verify.run_phase(name, tools, inputs, phases=PHASES, fresh=name == "proof") for name in PHASES}
    compare(trials)
    archive = Path(tempfile.mkdtemp(prefix="verify-k2-", dir=ROOT / ".evidence"))
    with (archive / "check.log").open("w") as log:
        subprocess.run(["./dev", "check"], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)
    require(snapshot(ROOT) == inputs, "candidate changed during verification")
    summary = archive / "summary.json"
    summary.write_text(json.dumps(dict(candidate_sha256=candidate(inputs), pins=PINS, trials=trials,
                                       check_sha256=digest(archive / "check.log")), indent=2) + "\n")
    print("All trials, their comparison and ./dev check matched.")
    print(summary, digest(summary))


if __name__ == "__main__":
    try:
        k1_verify.main(sys.modules[__name__], full)
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K2 verification failed: {type(exc).__name__}: {exc}")
