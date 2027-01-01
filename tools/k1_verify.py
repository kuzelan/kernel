"""The checkpoints of stage K1. From the root of the checkout: python3 -I -B tools/k1_verify.py CACHE LEAN STORE.

The full run compiles every proof afresh, audits the controls and restoration, then rechecks the machine proofs
in one file. This verifier checks the pinned inputs, trial records and differences between the trials.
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
from dev_handoff import candidate, trial_result
import k03_pins
import k1_image
import k1_rocq
import k1_slot
import k10_externs
import k11_rocq
import k12_verify

# The reviewed specifications, definitions and tables of cases. A later row that changes one changes its digest here.
PINS = {
    "docs/k1-regions.md": "c30c59b5861c0fa69a768112114a4dff8b0033fb8067f2998d2b959c1f33fe7a",
    "docs/k1-entries.md": "63b6d1db9b932d49fbc1ac4dd29ee8216b6130e3722fb5fcdd68ee4b071136f8",
    "docs/k1-encoding.md": "a1c6ed9253487e1c6e47556f1e4b105a64388af08a56d74bf7baa3ef62a9ae36",
    "docs/k1-slot.md": "3ceda7d7d896c331a2946daf2b0e15290eca2e476c2c214ccea9f191be873133",
    "docs/k1-window.md": "599cf0fa6a8ceef5795d1bacef26f26bd18acb6cfaeab458d944f6d739a6f04b",
    "docs/k1-switch.md": "2329c24884aeafef84cc6808f7c0f84f59474211df690f438ba0b30d82823be9",
    "docs/k1-commit.md": "6cb249271341a3c757d1c68bcddc3278b424f719cb6a671f9ff9c437b0047e12",
    "proof/k11/Shared.v": "f2f7e623a005b881dc92d4f4fcf2cfb66488f7219aa9561c17aad3197c02c486",
    "proof/k1/Address.v": "fbab71c5932a920b60899af63977f98f72fd24cdbf0bfae858a775e4402452c3",
    "proof/k1/Region.v": "432edb904307a2687290ff139f1f549f3fe2380a4080701eeb9a6ac68a00a3fb",
    "proof/k1/Disjoint.v": "5553b514d1c69ba75fce1fe40882e01642f71123c1e713f0f4cb0a1da7ce93cd",
    "proof/k1/Napot.v": "dbb00708221843f3db085e30e615dc989e65f09181cc5aafb80bc1960eee525c",
    "proof/k1/Representable.v": "de8071d2645a870d487fb610c6d314122b0459b1a3fe81282d9f3607612e380f",
    "proof/k1/Rights.v": "5989c37a0c3771df954d0c584d839eeab4c42440371d7f41b531d4dd74e3d2a7",
    "proof/k1/Blocks.v": "eb3dbe70c998e8c485c867d69b9282fb771ea3b53868d6aab8f31c77ef0815ba",
    "proof/k1/Encoder.v": "ad30551201ba12f83612f49af4de40b8570025e840807fd018a7fa494c68869f",
    "proof/k1/Decoder.v": "e632f5bb9b5a02e84134afb8f743236a945d93855a621416ad6201d5c1d660c5",
    "proof/k1/Slots.v": "20282fd8e1093a2234e9b26f1d1bcd5f6565161c2d37e58fa4e305cda0f70b08",
    "proof/k1/Readback.v": "001d29dd8fc07acbee724dc540720f8b5df1d3cecc72a5a5ce4acefedf31903f",
    "kernel/slot.s": "b17682c6e9dcda460112af8a3880eb2042aaa28bb2bae1d6a47330c11dabc6ef",
    "proof/k1/slot.ld": "488a204605b3cf2a50aae23c38c077617e5b42904704497c4773c5955b935701",
    "proof/k1/Image.lean": "6f285379f43e68f390901c0effb05df42073a4f5d8845d7bd88a8fee4e5f47f0",
    "proof/k1/Masked.v": "155b147fbaa9aad220cd83a5d00c0666d94433bf09788b330c07107363653e00",
    "proof/k1/Unlocked.v": "a1670973959d4978de1dfd20235d480405940e435b85c55771469228e511e271",
    "proof/k1/Packed.v": "512c5ffd0c9ca9d524e1b80d4ce52d7cd9eecc03e81cabf89a160e6d059c8022",
    "proof/k1/Code.v": "2e76dd91074ab417d4e57aa1a601b8741cc4ebb336d40376ac9e58fb8d3e23de",
    "proof/k1/Routine.v": "78d009d88003ef7b6fd5ba030a9e33b199dd8440f9c98e050d1fbe9faaacf8c3",
    "proof/k1/Stuck.v": "688b4bf67d55c5063aa87379f8bd93e7da8b070526245bc91088eab31c66840d",
    "proof/k1/Placed.v": "938fe0cac8cbc37245aadc47ff79a8979e722ffe6950a8049b68b8173563d30d",
    "proof/k1/Priority.v": "6f171cd5b1b99c98721dcb2fa13d2b7f549da0a75ac779c8732ce8502ccf95e6",
    "proof/k1/Windows.v": "89ebaade5576d1805cf5764ec39576c3a96c52a4f58745a04f47468f2583e9be",
    "proof/k1/Stores.v": "f33c469289eb4e0d0e727fb2225e3e81b29b11c1c11588c0ef752ee9e81cb5c8",
    "kernel/switch.s": "87ee0dcbf7edc81abd3c1680e1d1cbcba2e62997597f083b82776ab0487db220",
    "proof/k1/SwitchCode.v": "ca357407d327dddede25a30e7de21ff95ebfd06d8ffcd4e7e97def28fdfa4303",
    "proof/k1/PmpCalls.v": "f40743c757af898072c97c3bd72e9fe21c5e035f6cfc3abf64d6d3d01526eb6c",
    "proof/k1/SwitchCheck.v": "dcfbbb946a6d42187eeddfee337248436fae79bd74e1e3e3ae44246a998bd36a",
    "proof/k1/Switch.v": "7bf258b4c5fb81b47ec6d800925f8233c66317af7d9d4bd84233097e5720679a",
    "proof/k1/SwitchRole.v": "939cb9ba1568d382723ed8a315786a4c50a4a294d5fd9a13e31cc764d9a6874f",
    "proof/k1/SwitchRuns.v": "fb856d0459e0fceb505a5ad13f3513091e08cbd1b9404ee0f20d19a5ae7c3f40",
    "proof/k1/SwitchPlaced.v": "7e67f0b7d6f354d809f407dfd13afece5bb4ecd8df2eef575aa1034398f57be4",
    "kernel/commit.s": "e3e4d1c4ef7287ef1acf32a8cd732f5c15f52dfa9b5966fd04459777e17bbab8",
    "proof/k1/CommitCode.v": "e0ecbca140594f7ab0fa63c1e4a06820ddcac8f9201eabb577b8575676c66197",
    "proof/k1/CommitSteps.v": "5c98074518a849940918834acd6ca685708e2404817ca381c72de20369579d1f",
    "proof/k1/MachineException.v": "89125a678224f14487695938098621c002b5a18fad0ad93cee8844541ada1f9b",
    "proof/k1/DeniedFetch.v": "639289e5654cbe6fd8dfbb365f32e02f62a00089da2f4ae68a31a20455836465",
    "proof/k1/Containment.v": "b957ec5599febe83c481359e6dfcb9f216a0b5c99131f08adca8be26a4e1654b",
    "proof/k1/CommitInstructions.v": "8bafbaa85b34afd0d7dddbc40492fb3995bd106920c02453949de3f0d96c2335",
    "proof/k1/CommitStart.v": "52f61dc8f2d9966c6dde9bf94e366637e73ce9d69b47f5dd1be79454acbb59d3",
    "proof/k1/Commit.v": "d2b3603afa01af70a4b99d9e3a11f4f0c6fe767f4ac768910831c7b3833f1c11",
    "proof/k1/Histories.v": "36ca327aadaa9ea0cd97e20ab3830486513ec5461f902613a108765291ae39c4",
    "proof/k1/CommitObligations.v": "250fd7d1a8075b27ee368ac2a2c55e76e93ebda60743d27f1327e30ec26a0650",
    "proof/k1/CommitSamples.v": "8959685cd7ddf0f877c46b4b5ac19ff37a0cfb03938c2d2f28a76c7e590963ec",
    "proof/k1/CommitRuns.v": "dc9bd2d3a7b9af09dca95959845d023760a871bb6b2613a87325850cbca45907",
    "proof/k1/HistoryRuns.v": "18925e64ff4887373f9db6a4e40a5f15245196ac9e37338afe5adeabc6d08298",
    "proof/k1/CommitPlaced.v": "36af6ef612783175e6a28a80013399254ecac13f700e9d0734013beca91b21ee",
}
REQUIRED = {*(f"tools/{prefix}k1_{name}.py" for name in ("image", "rocq", "slot", "verify", "recheck")
              for prefix in ("", "test_")), "tools/k1_externs.py", "tools/proofs.py", *PINS}
# Each phase is one trial, with its step and kind. A mutation has the name of its control.
PHASES = {"proof": ("K1.12", "proof"), "unchecked": ("K1.1", "mutation"), "empty": ("K1.2", "mutation"),
          "wrap": ("K1.2", "mutation"), "touching": ("K1.3", "mutation"), "overlap": ("K1.3", "mutation"),
          "alias": ("K1.3", "mutation"), "shifted": ("K1.4", "mutation"), "uneven": ("K1.4", "mutation"),
          "small": ("K1.4", "mutation"), "oversized": ("K1.4", "mutation"), "strict": ("K1.4", "mutation"),
          "executable": ("K1.5", "mutation"), "writeonly": ("K1.5", "mutation"), "locked": ("K1.5", "mutation"),
          "readonly": ("K1.5", "mutation"), "overgrant": ("K1.5", "mutation"),
          "flipped": ("K1.6", "mutation"), "doubled": ("K1.6", "mutation"), "narrow": ("K1.6", "mutation"),
          "capped": ("K1.6", "mutation"), "hidden": ("K1.7", "mutation"), "zeroed": ("K1.7", "mutation"),
          "grained": ("K1.7", "mutation"), "extra": ("K1.7", "mutation"),
          "lane": ("K1.8", "mutation"), "early": ("K1.8", "mutation"), "blind": ("K1.8", "mutation"),
          "always": ("K1.8", "mutation"),
          "default": ("K1.9", "mutation"), "shadow": ("K1.9", "mutation"), "kept": ("K1.9", "mutation"),
          "missing": ("K1.9", "mutation"), "straddle": ("K1.9", "mutation"),
          "retained": ("K1.10", "mutation"), "stale": ("K1.10", "mutation"), "upper": ("K1.10", "mutation"),
          "bytesfirst": ("K1.10", "mutation"), "rejectfirst": ("K1.10", "mutation"),
          "unmarked": ("K1.11", "mutation"), "oldvec": ("K1.11", "mutation"),
          "markfirst": ("K1.11", "mutation"), "anyrole": ("K1.11", "mutation"),
          "noclear": ("K1.12", "mutation"), "accrue": ("K1.12", "mutation"),
          "match": ("K0.11", "mutation"), "width": ("K0.12", "mutation"), "vector": ("K0.12", "mutation"),
          "restore": ("K1.12", "restore"), "recheck": ("K1.12", "proof")}
# The files that a control changes and Rocq still accepts. The controls in k1_rocq have none.
REACHED = {"match": ("Shared", "Handoff"), **k12_verify.REACHED,
           **dict.fromkeys(k1_slot.SLOT_CONTROLS, ("SlotFiles",)),
           **dict.fromkeys(k1_slot.SWITCH_CONTROLS, ("SwitchFiles",)),
           **dict.fromkeys(k1_slot.COMMIT_CONTROLS, ("CommitFiles", "CommitSamples"))}
NAMES, ROUTINES = list(k1_rocq.THEOREMS), list(k1_slot.THEOREMS)
MODULES = {*k11_rocq.MODULES, *NAMES, *k12_verify.step(None).MODULES, *ROUTINES}
# The files that a control breaks or leaves out. K1.8 imports K0.10, so K0.12's controls leave out both.
ABSENT = {"match": ("Sample", "Facts", "Instances", *NAMES, *ROUTINES),
          **{name: (broken, *k10_externs.MODULES, "Once", *ROUTINES)
             for name, (broken, _) in k12_verify.driver.CONTROLS.items()},
          **{name: (*NAMES[NAMES.index(broken):], *ROUTINES) for name, (broken, *_) in k1_rocq.CONTROLS.items()},
          **{name: tuple(ROUTINES[ROUTINES.index(first):]) for name, (first, *_) in k1_slot.BROKEN.items()}}
# The names that a file of K1 declares: definitions and theorems, the constructor of a record and its fields, and the
# constructors of an inductive type.
DECLARED = re.compile(r"^(?:Local )?(?:Theorem|Lemma|Definition|Fixpoint|Inductive|Record|Class|Ltac)\s+(\w+)|"
                      r":= (\w+)(?= \{)|[{;]\s*(\w+) :\s", re.M)
INDUCTIVE = re.compile(r"^Inductive .*?\.(?!\S)", re.M | re.S)


def check_names(own, others):
    """The recheck at the end of the stage puts all proofs in one file. So a name of K1 may stand nowhere else.

    Returns those names."""
    own = [re.sub(r"\(\*.*?\*\)", "", text, flags=re.S) for text in own]
    names = [name for text in own for found in DECLARED.findall(text) for name in found if name]
    names += [name for text in own for cases in INDUCTIVE.findall(text)
              for name in re.findall(r"(?::=|\|)\s*(\w+)", cases)]
    used = {word for text in others for word in re.findall(r"\w+", text)}
    clashes = sorted(name for name in set(names) if name in used or names.count(name) > 1)
    require(not clashes, f"used before: {clashes}")
    return set(names)


def preflight(cache, lean):
    inputs = k12_verify.preflight(cache, lean)
    require(REQUIRED <= inputs.keys(), f"missing inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)
    k03_pins.verify(cache)  # the reference tools, and not those of docs/replay.md
    model = cache / k03_pins.CHECKED
    check_names([Path(f"proof/k1/{name}.v").read_text() for name in (*NAMES, *ROUTINES) if name not in k1_slot.LINKED]
                + [k1_image.expected_rocq("normal", image).decode() for image in k1_slot.IMAGES.values()],
                [path.read_text() for path in (*Path("proof").glob("k[01]?/*.v"), *model.glob("*.v"))])
    return inputs


def run_phase(name, tools, inputs, *, fresh=False):
    step, kind = PHASES[name]
    control = ["--control", name] if kind == "mutation" else []
    command = [sys.executable, "-I", "-B", "tools/proofs.py", *tools, *control]
    if name == "recheck":
        command = [sys.executable, "-I", "-B", "tools/k1_recheck.py", *tools[:2]]
    elif fresh:
        command.append("--fresh")
    status, run = trial(ROOT, step, kind, ["--", *command])
    require(status == bool(control), f"{name}: exit {status}")
    record, output = json.loads((run / "trial.json").read_text()), (run / "output.log").read_text()
    trial_result(run / "trial.json", record, step)
    require([record[field] for field in ("kind", "argv", "exit_code", "inputs")] == [kind, command, status, inputs],
            f"{name}: the record is of another trial")
    result = output.splitlines()[-2:]
    if name == "recheck":
        counts = re.fullmatch(r"(\d+) with the functions of their direct report, (\d+) with more\n"
                              r"(\d+) reports over 83 variables in .+", "\n".join(result))
        require(counts and int(counts[1]) + int(counts[2]) == int(counts[3]), "incomplete one-file recheck")
    else:
        direct = r"\d+ loaded, \d+ compiled: .+\n\d+ assumption reports as expected in .+"
        require(re.fullmatch(direct, "\n".join(result)),
                f"{name}: did not reach the end")
        require(not fresh or result[0].startswith("0 loaded,"), "loaded proofs in a fresh build")
    print(*result, sep="\n", flush=True)
    lines = re.findall(r"^proof .*", output, re.M)
    proofs = dict(re.findall(r"^proof (\w+) ([0-9a-f]{64} [0-9a-f]{64})$", output, re.M))
    require(len(proofs) == len(lines), f"{name}: a proof is listed twice or without its key and object")
    return dict(run=run.name, exit=status, record_sha256=digest(run / "trial.json"), log_sha256=record["log_sha256"],
                result=result, proofs=proofs)


def compare(proofs):
    """proofs has the key and object of each accepted proof, by phase. A control may change only what it reaches."""
    clean = proofs["proof"]
    require(clean.keys() == MODULES, f"expected other proofs than {sorted(clean)}")
    require(proofs["restore"] == clean, "the restoration has other proofs")
    for name in proofs.keys() - {"proof", "restore"}:
        absent = clean.keys() - proofs[name].keys()
        require(absent == set(ABSENT[name]), f"{name} left out {sorted(absent)}")
        changed = {proof for proof, found in proofs[name].items() if found != clean[proof]}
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
    trials = {name: run_phase(name, tools, inputs, fresh=name == "proof") for name in PHASES}
    compare({name: found["proofs"] for name, found in trials.items() if name != "recheck"})
    require(trials["proof"]["result"][1].split()[0] == trials["recheck"]["result"][1].split()[0],
            "different proof counts in the direct and one-file runs")
    archive = Path(tempfile.mkdtemp(prefix="verify-k1-", dir=ROOT / ".evidence"))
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
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K1 verification failed: {type(exc).__name__}: {exc}")
