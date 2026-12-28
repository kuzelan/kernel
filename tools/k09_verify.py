"""The K0.9 checkpoint verifier. From the checkout root: python3 -I -B tools/k09_verify.py CACHE LEAN [--phase NAME]."""

from functools import partial
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import digest, require
import k03
import k03_pins as pins
from k03_verify import UNUSED, sha, single
import k05
import k05_externs
import k05_image
import k05_verify
from k05_verify import resources
import k06
import k06_verify
from k06_verify import compare, direct, exports, identities, stages
import k07
import k07_externs
import k07_verify
import k09 as driver
import k09_externs as universal
import k09_image

FROZEN = {"docs/k09-spec.md": "37d31e52b20f8fc7c3cc6c80d6ec00f6b61d5ad4e262c5700d94ca105296e8b2"}
# K0.7's own check_inputs fixes its proof and specification, and through K0.6's all earlier ones.
PINS = {
    **FROZEN,
    "proof/k09/window.s": "1da7c654646181fd6c7e91c8cb5177823c45d1a4319d258581b7b029389b5d31",
    "proof/k09/window.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k09/high.ld": "636990f230ae0245b21cd3f618da518bd081c21bbeadec17d4b3db636e82a49a",
    "proof/k09/Image.lean": "ba8948bab96b4ad311b83fd03d22065a9c90a001ffecd4feb22a8d332fa80554",
    "proof/k09/Loads.v": "ccaedac6f8c9a426a482ac51a3d9f80d3f43efe468a55f1dac11609bca788c15",
    "proof/k09/Access.v": "bfb2de87d47431deceede8ce863d6c8ef82ee27ecb117d3ce22278dcbd5931d9",
    "proof/k09/Fault.v": "3a2c71d2e7e551a343d14a52eea5fa909d3b4bc8ad899fd2edc9169a124ad99f",
    "proof/k09/Program.v": "3e23a1dc2b4463ffd3cf4decca612a256e29ee75e2bac50eb93c32435bd8888c",
    "proof/k09/Window.v": "9fde6ee242c92e3cb1feda7953f92979c78fdc09842d1cf01d56a7c28f68d39a",
    "proof/k09/Denied.v": "1dbc2cff543206ec2c4513a0eb5fb405d9573f6ef0b9c249a121613e06c424be",
    "evidence/K0.7.md": "d443ba21283bbf1c464f3a57b6b11c4a7edd68ada278220dd29e5e227d1f865e",
}
REQUIRED = {"tools/k09.py", "tools/k09_externs.py", "tools/k09_image.py", "tools/k09_verify.py",
            "tools/test_k09_image.py", "tools/test_k09_verify.py", "evidence/K0.9.md", *PINS}
NAME, TOOLS, TRIALS = "k09", ("cache", "lean"), {"K0.9": "tools/k09.py"}
TESTS = ("k09_verify", "k09_image")
MATCHED = "Proof with witness, the control and the restored replay matched."
# Each phase is one trial: the step it belongs to, its kind and the control it applies.
PHASES = {"proof": ("K0.9", "proof", None), "permit": ("K0.9", "mutation", "permit"),
          "restore": ("K0.9", "restore", None)}
UNIVERSAL = {
    False: "1a4a5c8248a17a71e1557df4077e09a5278419555936966858413070a014cec7",
    True: "b75250ba00db571c87287bf4f3374ead17b309087d85ccc84327d916bc042d76",
}
UNIVERSAL_DENIED = "2cc729ed1641b4bd4554ec9fef57c9917a848f417f4133348888d48034775792"
# All that the changed permission may alter. The last two objects are absent.
CHANGED = {"proof/k09/window.s", "build/k09/LoadFiles.v", "build/k09/LoadFiles.vo", "build/k09/Window.vo",
           "build/universal/Universal.v", "build/universal/Universal.vo", "build/universal/UniversalCheck.vo",
           "build/universal/UniversalRequired.vo", "build/universal/UniversalResumed.vo",
           "build/k09/Denied.vo", "build/universal/UniversalDenied.vo"}
MODULES = (*universal.PRIOR, *universal.MODULES, "Denied")


def preflight(cache, lean):
    inputs = k06_verify.preflight(cache, lean)
    k07_verify.check_inputs(inputs)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing checkpoint inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def dependencies(arguments, control=None):
    """Expected direct dependency classes on the pinned model, after K0.7's and K0.8's proofs."""
    closed = """ram_load_exact reply_extends serve_extends exec_extends serve_exact serve_complete performs_serves
        serves_as serves_read serves_write serves_fetch serves_load serves_in serves_after serves_completes
        entry_match checks due_exact serves_bind whole_word unmasked same_page fault_delivered load_word_encodes
        next_page_encodes halve_twice_encodes add_ones_encodes write_address_encodes set_rights_encodes
        write_rights_encodes read_address_encodes read_rights_encodes this_page_encodes same_slots does_next_page
        does_this_page does_halve_twice does_add_ones does_set_rights address_kept same_bytes always_due
        nothing_enabled passed_updated below_window program_ram off_stage all_off off_legal fence_illegal
        illegal_traps loading_stage slot_history installed_access passed_next backed_layout backed_word load_words"""
    result = k07_verify.dependencies(arguments, "exchange")  # without K0.8's QEMU comparison
    result.update(dict.fromkeys(closed.split(), set()))
    result["fetch_serves"] = {"plat_term_write"}
    for name in ("does_write_address", "does_write_rights", "does_read_address", "does_read_rights"):
        result[name] = {"get_16_random_bits"}
    for name in ("acts", "load_allowed", "load_denied"):
        result[name] = set(arguments) - {"valid_reservation"}
    for name in ("opens_at called_serves turns_at stage_turns stage_retires turns_serve setup_turns load_turn "
                 "program_turns load_outcome linked_outcomes linked_load load_witness").split():
        result[name] = set(arguments)
    if control != "permit":
        result.update(denied_load_required=set(arguments), linked_word_denies=set())
    return result


def exported(proofs, arguments):
    """What Universal exports: the proofs of each step in turn, after that step's definitions."""
    older = [name for name in proofs if name in k06_verify.dependencies(arguments, True)]
    prior = [name for name in proofs if name in k07_verify.dependencies(arguments, "exchange") and name not in older]
    return (*k07_externs.k06.EXPORTS, *older, *k07_externs.EXPORTS[1:], *prior,
            *universal.EXPORTS, *proofs[len(older) + len(prior):])


def generated(control):
    """The pinned sources of the universal recheck."""
    return {"Universal": UNIVERSAL[control == "permit"], "UniversalCheck": k05_verify.UNIVERSAL_CHECK,
            "UniversalRequired": k06_verify.UNIVERSAL_REQUIRED, "UniversalResumed": k07_verify.UNIVERSAL_RESUMED,
            "UniversalDenied": UNIVERSAL_DENIED}


def semantics(verifier, raw, sources, model, control):
    """What the outputs of one trial show. verifier is this module or a later one with the same names."""
    driver = verifier.driver
    externals = k05_externs.inventory(model)
    arguments = [key for key in externals if key not in UNUSED]
    require(len(arguments) == 73, "unexpected K0.3 active external inventory")
    rejected = driver.CONTROLS.get(control, ())
    rows = [driver.witnesses(name, raw[name], control) for name in driver.WITNESSED][-1]
    require(driver.witnesses("Universal", raw["Universal"], control) == rows, "direct/universal observations")
    for name, theorems in driver.CHECKED.items():
        if name in rejected:
            driver.rejection(control, name, sources[name], 1, raw[name])
            continue
        for theorem in theorems:
            require(k03.checked(raw[name], theorem), f"{name}: missing {theorem}")
    reports = direct(raw, sources, verifier.dependencies(arguments, control),
                     [name for name in verifier.MODULES if name not in rejected])

    obligations = sum(driver.RESTATED.values(), ())
    proofs = [name for name in reports if name not in obligations]
    # One report covers a term that uses every lemma. The rest are the inhabitants.
    require(re.findall(r"existT _ \(@(\w+)\)", sources["Universal"]) == proofs, "lemmas without a report")
    closed = 1 + len(externals)
    taken = exports("Universal", raw["Universal"], verifier.exported(proofs, arguments), externals, closed)
    for name, bound in driver.universal.bindings(externals).items():
        require(taken[name] == bound, "wrong binding: " + name)
    for name, restated in driver.RESTATED.items():
        if name not in rejected:
            taken.update(exports(name, raw[name], restated, externals, len(restated)))
            closed += len(restated)
    # Tactics add some unused externals. None that a proof depends on may be missing.
    for name, needed in reports.items():
        require(set(needed) <= set(taken[name]), "external not quantified: " + name)
    return dict(observations=rows, direct_reports=reports, exported_arguments=taken, combined_closed=closed,
                inhabitants=len(externals))


def audit_step(verifier, run, data, tmp, supervision, cache, lean, control):
    driver = verifier.driver
    log = (run / "output.log").read_bytes()
    text = log.decode()
    rejected = driver.CONTROLS.get(control, ())
    require("Traceback" not in text and text.count("Error:") == len(rejected), "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    raw, metadata = stages(log, {name: int(name in rejected) for name in driver.STAGES},
                           lambda name: driver.command(name, cache, lean, work))
    images, linked = {}, {}
    for name, (image, _) in driver.IMAGES.items():
        images[name] = found = image.audit_log(raw[name], lean, cache / k05.ZIG)
        case = found.pop("case")
        require(case == driver.cases(control)[name], f"linked case is {case}")
        linked[image.FILES] = k05_image.linked_from_log(raw[name])
    model = (cache / pins.CHECKED / "rv64d.v").read_bytes()
    files = driver.sources(*linked.values())
    files.update(driver.universal.generate(model, files))
    ids = identities(text, cache, files,
                     {str(path): sha(source.encode()) for path, source in driver.assemblies(control).items()},
                     driver.folder, rejected, verifier.generated(control))
    for path, found in zip(linked, images.values(), strict=True):
        require(ids[str(path)] == found[path.name], "compiled input differs from Lean extraction")
    own = images.popitem()[1]
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"], case=case,
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), harness_seconds=data["finished"]-data["started"],
                stages=metadata, artifacts=own, prior_artifacts=images, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(verifier, raw, files, model, control))


audit = partial(audit_step, sys.modules[__name__])


def compare_all(trials):
    """The control against the clean trial and the restoration."""
    compare({"proof": trials["proof"], "mutation": trials["permit"], "restore": trials["restore"]}, CHANGED,
            ("Window", "Universal", *driver.CONTROLS["permit"]), driver.OBLIGATIONS)


if __name__ == "__main__":
    try:
        k07_verify.main(sys.modules[__name__])
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.9 verification failed: {exc}")
