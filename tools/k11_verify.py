"""The audit of K0.11's trials. From the checkout root: python3 -I -B tools/k11_verify.py CACHE LEAN [--phase NAME]."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import digest, require
from k03_verify import sha, single
import k05_verify
from k05_verify import resources
from k06_verify import stages
import k07_verify
import k11 as driver

FROZEN = {"docs/k11-spec.md": "1e43d6245735c3eb717fdc4d3fcec5aba0dca4451a45810cda5bb1abbf0ca070"}
PINS = {
    **FROZEN,
    "proof/k01/Authority.lean": "350b2e531dc70f53397f2c932bea798ea8791bbc315049c73ae4b84b666201de",
    "proof/k02/Profile.lean": "e2b399300c714bac63ae2c631da5c8b70bc8aa29d799d37159efeacbaacf592f",
    "proof/k11/Shared.lean": "147ac12c8cf8a16d1d805440e117ba60e9b204844cad737e1f2ca5fae023e8f4",
    "proof/k11/Facts.lean": "cdf0ea3d783f1241ddf4d6969398f0605b939f6b7f60cff9b33f802174cd98e6",
}
REQUIRED = {"tools/k11.py", "tools/k11_verify.py", "tools/test_k11_verify.py", "evidence/K0.11.md", *PINS}
NAME, TOOLS, TRIALS = "k11", ("cache", "lean"), {"K0.11": "tools/k11.py"}
TESTS = ("k11_verify",)
MATCHED = "Definitions with their instances, the control and the restored replay matched."
PHASES = {"proof": ("K0.11", "proof", None), "match": ("K0.11", "mutation", "match"),
          "restore": ("K0.11", "restore", None)}
# Every theorem of K0.11 with the axioms of Lean that it uses.
AXIOMS = {
    "": """
        accepted_split diagnostic_split fault_split table_formed grants_free change_not_approved
        diagnostic_refused accepted_supported candidate_valid entry_envelope Example.idle_refused
        Example.priced Example.priced_fails Example.ids Example.poked Example.mismatch_unseen
        Example.ticks_steady Example.derived Example.entry_pc Example.toy_runs Example.early""",
    "propext": """
        matched_checked mismatched_checked Part.mem_all Client.mem_both ReadKey.mem_both formed change_formed
        found_inside page_large pad_beyond same_content fault_refused images_apart approved_iff_granted
        unseen_free Example.refused Example.valid Example.valid_refused Example.sized_fails
        Example.faithful_fails Example.distinct Example.distinct_fails Example.supported
        Example.supported_fails Example.nonempty Example.entry_fails Example.envelope_fails
        Example.structural_fails Example.diagnostic_fails Example.alike Example.alike_empty Example.steady
        Example.env_fails Example.derived_fails Example.beats Example.boots Example.stall_fails""",
    "propext, Quot.sound": """
        apart assemble_byte assemble_holds loaded_entry same_bytes linked_unique four_code four_input
        four_byte user_work deadline_fits Example.sized Example.grant_injective Example.value_injective
        Example.faithful Example.linked_fails""",
    "propext, Classical.choice, Quot.sound": """
        content_short structural_exists shared_free branches buildable supported_accepted four_zero
        entry_generalises Example.image_accepted Example.linked_bytes Example.builder_fails Example.diagnostic
        Example.fault_fails Example.starts Example.slow_fails Example.stuck_fails Example.frozen_fails
        Example.picky_fails""",
}


def preflight(cache, lean):
    inputs = k05_verify.preflight(cache, lean)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing K0.11 inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def reports(output):
    found = re.findall(r"^'K11\.(\S+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$", output, re.M)
    require(len(found) == len(dict(found)) == output.count("'K11."), "repeated or unreadable axiom report")
    return dict(found)


def semantics(output, control, text):
    """What Lean printed. The earlier steps print the same lines in every trial."""
    known = {name: axioms for axioms, group in AXIOMS.items() for name in group.split()}
    own = "".join(Path(name).read_text() for name in (driver.SHARED, driver.FACTS))
    proved = re.findall(r"^theorem (?:Example\.)?(\S+)", own, re.M)
    require(sorted(proved) == sorted(name.removeprefix("Example.") for name in known), "theorem without a report")
    earlier = output[:output.index("'K11.")]
    if control:
        accepted = "'K11.matched_checked' depends on axioms: [propext]\n"
        require(output == earlier + accepted + driver.rejection(text), "expected only the grant part to fail")
        known = {"matched_checked": "propext"}
    require(reports(output) == known and "error" not in (earlier if control else output), "changed Lean output")
    return dict(earlier=sha(earlier.encode()), axioms=known)


def audit(run, data, tmp, supervision, cache, lean, control):
    log = (run / "output.log").read_bytes()
    text = log.decode()
    require("Traceback" not in text, "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    raw, metadata = stages(log, {"check": int(control is not None)}, lambda _: (Path("."), driver.command(lean)))
    source = driver.source(control)
    ids = dict(reversed(row) for row in re.findall(r"^([a-f0-9]{64}) (.+)$", text, re.M))
    require(ids == {str(driver.CHECKED): sha(source.encode())}, "wrong checked source")
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"],
                case="one rejected premise" if control else "all definitions", combined_closed=0,
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), harness_seconds=data["finished"]-data["started"],
                stages=metadata, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(raw["check"], control, source))


def compare_all(trials):
    clean, control, restore = (trials[name] for name in ("proof", "match", "restore"))
    require(len({trial["workdir"] for trial in (clean, control, restore)}) == 3, "reused trial copy")
    for trial in (control, restore):
        for key in ("candidate_sha256", "packet_sha256", "earlier"):
            require(trial[key] == clean[key], "changed " + key)
    require(restore["identities"] == clean["identities"] and restore["axioms"] == clean["axioms"]
            and restore["stages"][0]["sha256"] == clean["stages"][0]["sha256"], "restore differs from the clean trial")
    require(control["identities"] != clean["identities"], "the control changed nothing")


if __name__ == "__main__":
    try:
        k07_verify.main(sys.modules[__name__])
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.11 verification failed: {exc}")
