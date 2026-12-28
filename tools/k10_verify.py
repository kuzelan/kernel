"""The K0.9-K0.10 checkpoint. From the checkout root: python3 -I -B tools/k10_verify.py CACHE LEAN [--phase NAME]."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import require
import k07_verify
import k09_verify
from k06_verify import changes, compare
import k10 as driver
import k10_externs as universal

FROZEN = {**k09_verify.FROZEN, "docs/k10-spec.md": "06f2a9211e63cd78ab66966b3ce31e65d369fe352d85b548a71d24c9744e200c"}
# K0.9's own check_inputs fixes its proof and specification, and through K0.7's all earlier ones.
PINS = {
    **FROZEN,
    "proof/k10/timer.s": "226f323ddc3eb5889e8fc2a170cf5852eb18351fca3ea0f9654d96d1ba5886aa",
    "proof/k10/timer.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k10/high.ld": "636990f230ae0245b21cd3f618da518bd081c21bbeadec17d4b3db636e82a49a",
    "proof/k10/Image.lean": "903c9e15d3ca61731d8a3513534ff095cac5a474faa36211422ba29adad2f02f",
    "proof/k10/Clock.v": "592a1a361c904787b2e0af90a5a5db9aad8cce30b8e28cbde20047861c49c618",
    "proof/k10/Handler.v": "52d311c2f463a15fbd3e366e79e0de6fca75c343117d5a76ba0768acae5fd73d",
    "proof/k10/Track.v": "46a1ece0d77af494c3586d79322d6de1e940901638082c3d0291fecd69537bbc",
    "proof/k10/Pace.v": "814fb60f21b59b1985213374c0d0d3cdefb69cddf245592a3afec72d0cbaa6ff",
    "proof/k10/Timer.v": "4a8a42cc0c9c117682b793dffa349963b73618cee89df5596433eb719dfa7d41",
    "proof/k10/Quiet.v": "e823c84a09e4757ab50bb2ce20a96399e815095bf30796f50157278116e1708e",
    "proof/k10/Runs.v": "fa87bacefaed4df468c07c67a97f1690ab43aecd32f428cb9c49960c31a123c6",
    "proof/k10/Once.v": "b9ff33cecabfe0626a7517258c7963f86692b55d22b5572e5de21f14ee7683d0",
}
REQUIRED = {"tools/k10.py", "tools/k10_externs.py", "tools/k10_image.py", "tools/k10_verify.py",
            "tools/test_k10_image.py", "tools/test_k10_verify.py", "evidence/K0.10.md", *PINS}
NAME, TOOLS, TRIALS = "k10", ("cache", "lean"), {"K0.9": "tools/k09.py", "K0.10": "tools/k10.py"}
TESTS = ("k09_verify", "k09_image", "k10_verify", "k10_image")
MATCHED = "Proofs with witnesses of both steps, all three controls and the restored replay matched."
# Each phase is one trial: the step it belongs to, its kind and the control it applies. A trial of K0.10 contains
# all of K0.9, so the clean one and the restoration serve both steps.
PHASES = {"proof": ("K0.10", "proof", None), "permit": ("K0.9", "mutation", "permit"),
          "drop": ("K0.10", "mutation", "drop"), "early": ("K0.10", "mutation", "early"),
          "restore": ("K0.10", "restore", None)}
UNIVERSAL = {
    None: "5e2ef46900de73afbbe170f0eaa83b8983d81e5fbceea3bcce431e8a412bdb94",
    "drop": "efc4d1110d54770a2caf6993c1bd3601756238629044ea34dc833b87ef88c764",
    "early": "6220cfbc23ffd991b6e4209dd25fb6861f4c2b30fea3ddad48d1039b9fd3c820",
}
UNIVERSAL_ONCE = "c95d0fe393f2be80ab11e210c4b511bdc9f68bb8eca1180c150715eddd68e171"
UNIVERSAL_FILES = {f"build/universal/{name}.vo" for name in ("Universal", *driver.RESTATED)}
# All that either changed instruction may alter. The object of Once and that of UniversalOnce are absent.
CHANGED = {"proof/k10/timer.s", "build/k10/TimerFiles.v", "build/k10/TimerFiles.vo", "build/k10/Runs.vo",
           "build/k10/Once.vo", "build/universal/Universal.v", *UNIVERSAL_FILES}
MODULES = (*universal.PRIOR, *universal.MODULES, "Once")


def preflight(cache, lean):
    inputs = k09_verify.preflight(cache, lean)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing checkpoint inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def dependencies(arguments, control=None):
    """Expected direct dependency classes on the pinned model, after K0.9's proofs."""
    closed = """not_delivered timer_delivered ticks interrupt_set timer_code interrupt_saves save_x5_encodes
        read_cause_encodes if_interrupt_encodes read_return_encodes step_return_encodes write_return_encodes
        do_nothing_encodes jump_over_encodes jump_early_encodes stay_encodes timer_address_encodes
        move_deadline_encodes restore_x5_encodes range_start device_unmatched device_open does_step_return
        does_nothing does_timer_address bit_is_zero jump_performs user_traps call_delivered tracked_ground
        due_tracked frame_later aligned_value spots entry_moves view_moves event_clock tick_moves armed_start
        armed_legal paced_length run_counts run_traps only_fetches answers eight_more normal_flags same_view
        kept_integers quiet_tracked quiet_again timer_words"""
    result = k09_verify.dependencies(arguments)
    result.update(dict.fromkeys(closed.split(), set()))
    for name in ("does_save_x5", "does_read_cause", "does_restore_x5", "does_read_return", "does_write_return"):
        result[name] = {"get_16_random_bits"}
    for name in ("moves_deadline", "does_branch", "does_jump"):
        result[name] = set(arguments) - {"valid_reservation"}
    for name in ("interrupts tracked_turns retires_tracked one_call paced_calls paces_serve follows timer_runs "
                 "one_interrupt other_ends resumes_quiet repeated_entry quiet_finish linked_timer linked_traps "
                 "timer_witness").split():
        result[name] = set(arguments)
    if not control:
        result.update(one_call_required=set(arguments), one_delivery_required=set(arguments), linked_words_normal=set())
    return result


def exported(proofs, arguments):
    earlier = [name for name in proofs if name in k09_verify.dependencies(arguments)]
    return (*k09_verify.exported(earlier, arguments), *universal.EXPORTS, *proofs[len(earlier):])


def generated(control):
    return {**k09_verify.generated(None), "Universal": UNIVERSAL[control], "UniversalOnce": UNIVERSAL_ONCE}


def audit(run, data, tmp, supervision, cache, lean, control):
    """K0.9's control is a trial of K0.9 alone."""
    verifier = k09_verify if control in k09_verify.driver.CONTROLS else sys.modules[__name__]
    return k09_verify.audit_step(verifier, run, data, tmp, supervision, cache, lean, control)


def compare_all(trials):
    """Each control against the clean trial, and the restoration of both steps."""
    clean, permit = trials["proof"], trials["permit"]
    require(len({trial["workdir"] for trial in trials.values()}) == len(trials), "reused trial copy")
    for control in driver.CONTROLS:
        compare({"proof": clean, "mutation": trials[control], "restore": trials["restore"]}, CHANGED,
                ("Runs", "Universal", *driver.CONTROLS[control]), driver.OBLIGATIONS, driver.IMAGES)
    for name in ("drop", "early", "restore"):
        require(trials[name]["prior_artifacts"] == clean["prior_artifacts"], f"{name} changed K0.9's files")

    # K0.9's control has none of K0.10's modules. All else in it has to be as in the clean trial.
    own = {*universal.MODULES, "Once", "UniversalOnce"}
    require(permit["candidate_sha256"] == clean["candidate_sha256"], "permit changed candidate_sha256")
    require(changes(clean["prior_artifacts"]["image"], permit["artifacts"]) == permit["artifacts"].keys(),
            "unexpected image artifacts")
    expected = {str(driver.folder(name) / (name + suffix)) for name in own for suffix in (".v", ".vo")}
    expected |= {str(driver.ASSEMBLY), *k09_verify.CHANGED}
    altered = changes(clean["identities"], permit["identities"])
    require(altered == expected, f"unexpected permit: {sorted(altered ^ expected)}")
    transcripts = changes(*({s["name"]: s["sha256"] for s in trial["stages"]} for trial in (clean, permit)))
    require(transcripts - {"image"} == {"timer_image", *own, "Window", "Universal",
                                          *k09_verify.driver.CONTROLS["permit"]},
            f"unexpected permit transcripts: {sorted(transcripts)}")
    for key in ("direct_reports", "exported_arguments"):
        require(all(clean[key][name] == value for name, value in permit[key].items()), "permit changed " + key)


if __name__ == "__main__":
    try:
        k07_verify.main(sys.modules[__name__])
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.9-K0.10 verification failed: {exc}")
