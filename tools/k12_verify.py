"""The K0.11-K0.12 checkpoint. From the checkout root: python3 -I -B tools/k12_verify.py CACHE LEAN [--phase NAME]."""

from functools import partial
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import require
import k05_externs
import k07_verify
import k09_verify
import k10_verify
import k11_verify
from k06_verify import changes
import k10_externs
import k12 as driver
import k12_externs as universal

FROZEN = {**k11_verify.FROZEN, "docs/k12-spec.md": "fc9ac770d42fe828f80c18d871911c7bea46ee893f9e480b0f190bb0bc07135b"}
# K0.10's and K0.11's own check_inputs fix their proofs and specifications, and through K0.9's all earlier ones.
PINS = {
    **FROZEN,
    "proof/k12/Alternatives.v": "6d2e09c6faed828197969b4931627a019228c9ac21c270b36437d6d1f1250216",
    "proof/k12/Table.v": "e1fb8592d8c86d4251ab8cc35b1af74b519936444e883306fafa9baaec9ca297",
    "proof/k12/Compare.v": "98846ae9a6a9ace09f1fb7eafa013977c6d748e823f88cf31fbecfde851d2adc",
    "proof/k12/Partition.v": "022c2598096f1d705ec3729211c39ffe643dca1e7ae0103c7e0320c2ebe78cf1",
    "proof/k12/Supply.v": "652cd6f73118b5236de3380e15796b2ebfb786895e2441829d5a47d65c15ef50",
    "proof/k12/Split.v": "92646ac5c4f36cded81719e8ba329de78d68b4b200d0e4eee5d5d244c3bc14fb",
    "proof/k12/Guard.v": "fb0919bc0c72cc5ee52fd074a670706ac6c7474488083a9ddfa453801801204e",
    "proof/k12/Assembled.v": "25349c46a17018a53f4f6801d47bf540a9dddd7f69a7ad90b82b21ab268390f5",
    "proof/k12/Parts.v": "55274773132b7c9376d10e207012431b78f7c091fca89adecf45655152fa9e74",
    "proof/k12/Registers.v": "ce69bf25fc9a3fd5eeafd6b8273eee4cb188d387d387cdf65f064674721621f0",
    "proof/k12/Execute.v": "aefa172f994358bcaeb99c61e199564cd3e7f19c8d976b67a70f0ed71d7bd37e",
    "proof/k12/OneLoad.v": "e6cc6871224733886033c0f9865bf5256b3e215d993128b67466f49d237ca7bc",
    "proof/k12/Pair.v": "82ae0af588282500c2b2ce2dabb99bb671d31ff5c6e554571e3d80318716a8b7",
    "proof/k12/Witness.v": "fc28fece39f174cd9f2d80cd2f6e5dc8b89529d4705725561c4addc9e0638402",
    "proof/k12/Covered.v": "8cf8d272518d98a735548b95f6fcf5e57ed16feea02ae970f20053d8d1b284e5",
    "proof/k12/Matched.v": "1e85dac16676f3bcdba7ca54d0764043ac1f87807c3fd868a994c62daaab5f70",
}
REQUIRED = {"tools/k12.py", "tools/k12_externs.py", "tools/k12_verify.py", "tools/test_k12_verify.py",
            "evidence/K0.12.md", *PINS}
NAME, TOOLS, TRIALS = "k12", ("cache", "lean"), {"K0.11": "tools/k11.py", "K0.12": "tools/k12.py"}
TESTS = ("k11_verify", "k12_verify")
MATCHED = "Definitions, proofs with witnesses, all three controls and both restored replays matched."
# Each phase is one trial: the step it belongs to, its kind and the control it applies. The clean trial of K0.12 and
# its restoration contain the proofs of K0.5 to K0.10. Its controls leave out K0.10, which nothing in them uses.
PHASES = {"definitions": ("K0.11", "proof", None), "proof": ("K0.12", "proof", None),
          "match": ("K0.11", "mutation", "match"), "width": ("K0.12", "mutation", "width"),
          "vector": ("K0.12", "mutation", "vector"), "definitions-restore": ("K0.11", "restore", None),
          "restore": ("K0.12", "restore", None)}
UNIVERSAL = {
    None: "57ef749acbbf91726994be5f94d1f80f95b3780650db4a57936c8a359de97740",
    "width": "b9f4e852c6341e075dde7fcd1ee7906e77570c0b23dc92fcc666cc2808e393a6",
    "vector": "9204dc25a41d882299d1092a81c3d37a8ae0e53e0110c5048d5ff71225ad1065",
}
UNIVERSAL_COVERED = "2e70dfa2201ca0fa5bee5cb016c27a4999dab6db42ae0276104ecfe2098abab8"
UNIVERSAL_MATCHED = "b02688edf75fb37eb9098c7f54fe280a5d918fccc9ebabd0d9b1948e4fdd3d48"
# The modules that each changed line reaches, apart from those that have to be rejected.
REACHED = {"width": ("Table", "Compare", "Partition", "OneLoad", "Pair", "Witness", "Matched"),
           "vector": ("Pair", "Witness")}
# The modules whose output it changes. A changed theorem would show in all of these.
PRINTED = {"width": (), "vector": ("Witness",)}
# Classes of assumptions on the pinned model. Every other proof of K0.12 uses no external.
ACTIVE = ("sret_refused", "load_runs", "user_acts")  # all but valid_reservation
ALL = ("call_finishes", "load_step", "load_shows", "load_pair", "matching_required")


def preflight(cache, lean):
    inputs = k10_verify.preflight(cache, lean)
    k11_verify.check_inputs(inputs)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing checkpoint inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def step(control):
    """The names that k09_verify.audit_step needs for a trial of K0.12."""
    prior, shape = k09_verify if control else k10_verify, driver.shape(control)
    broken = driver.OBLIGATIONS[driver.CONTROLS[control][0]] if control else ()

    def dependencies(arguments, _=None):
        """Expected direct dependency classes on the pinned model, after those of the earlier proofs."""
        result = prior.dependencies(arguments)
        for module in (*universal.MODULES, *universal.FIXED):
            for name in k05_externs.reports(Path(f"proof/k12/{module}.v").read_text()):
                result[name] = set(arguments) - {"valid_reservation"} if name in ACTIVE else set()
        result.update({name: set(arguments) for name in ALL})
        return {name: needed for name, needed in result.items() if name not in broken}

    def exported(proofs, arguments):
        earlier = [name for name in proofs if name in prior.dependencies(arguments)]
        return (*prior.exported(earlier, arguments), *universal.EXPORTS, *proofs[len(earlier):])

    def generated(_):
        return {**prior.generated(None), "Universal": UNIVERSAL[control], "UniversalCovered": UNIVERSAL_COVERED,
                "UniversalMatched": UNIVERSAL_MATCHED}

    result = SimpleNamespace(driver=shape, MODULES=shape.MODULES, dependencies=dependencies, exported=exported,
                             generated=generated)
    result.audit = partial(k09_verify.audit_step, result)
    return result


def audit(run, data, tmp, supervision, cache, lean, control):
    audit_one = k11_verify.audit if run.name.startswith("K0.11-") else step(control).audit
    return audit_one(run, data, tmp, supervision, cache, lean, control)


def compare_all(trials):
    """Every control against the clean trial of its step, and both restorations."""
    require(len({trial["workdir"] for trial in trials.values()}) == len(trials), "reused trial copy")
    require(len({trial["candidate_sha256"] for trial in trials.values()}) == 1, "changed candidate_sha256")
    k11_verify.compare_all({"proof": trials["definitions"], "match": trials["match"],
                            "restore": trials["definitions-restore"]})
    clean, restored = trials["proof"], trials["restore"]
    require(restored["packet_sha256"] == clean["packet_sha256"], "changed packet_sha256")
    for key in ("case", "artifacts", "prior_artifacts", "identities", "observations", "direct_reports",
                "exported_arguments", "combined_closed"):
        require(restored[key] == clean[key], "restore changed " + key)
    require(transcripts(clean, restored) == set(), "restore changed transcripts")

    # A control has none of K0.10's modules. All else in it has to be as in the clean trial.
    own = {*k10_externs.MODULES, "Once", "UniversalOnce"}
    absent = {str(k10_verify.driver.folder(name) / (name + suffix)) for name in own for suffix in (".v", ".vo")}
    for control, (changed, _, _) in driver.CHANGES.items():
        trial, rejected = trials[control], driver.CONTROLS[control]
        require(trial["packet_sha256"] == clean["packet_sha256"], "changed packet_sha256")
        require(trial["artifacts"] == clean["prior_artifacts"]["image"], f"{control} changed K0.9's files")
        objects = {f"{driver.PROOF}/{name}.vo" for name in (*REACHED[control], rejected[0])}
        objects |= {f"build/universal/{name}.vo" for name in ("Universal", *driver.shape(control).RESTATED)}
        expected = {str(k10_verify.driver.ASSEMBLY), *absent, *objects, f"{driver.PROOF}/{changed}.v",
                    "build/universal/Universal.v"}
        altered = changes(clean["identities"], trial["identities"])
        require(altered == expected, f"unexpected {control}: {sorted(altered ^ expected)}")
        altered, expected = transcripts(clean, trial), {*own, *PRINTED[control], "Universal", *rejected}
        require(altered == expected, f"unexpected {control} transcripts: {sorted(altered ^ expected)}")
        for key in ("direct_reports", "exported_arguments"):
            require(all(clean[key][name] == value for name, value in trial[key].items()), f"{control} changed {key}")


def transcripts(before, after):
    """The stages that printed something else. The image stages print times, and each audit checks them."""
    found = changes(*({stage["name"]: stage["sha256"] for stage in trial["stages"]} for trial in (before, after)))
    return found - k10_verify.driver.IMAGES.keys()


if __name__ == "__main__":
    try:
        k07_verify.main(sys.modules[__name__])
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.11-K0.12 verification failed: {exc}")
