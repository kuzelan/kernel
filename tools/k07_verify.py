"""The K0.7-K0.8 checkpoint. From the checkout root: python3 -I -B tools/k07_verify.py CACHE LEAN QEMU [--phase NAME]."""

import argparse
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import ROOT, digest, require, snapshot
from dev_handoff import candidate
import k03
import k03_pins as pins
from k03_verify import RSS_LIMIT, UNUSED, disk_usage, sha, single, storage_roots
import k05
import k05_externs
import k05_image
import k05_verify
from k05_verify import auxiliary, private, resources, save
import k06
import k06_externs
import k06_verify
from k06_verify import changes, compare, direct, exports, identities, run_phase, stages
import k07 as driver
import k07_externs as universal
import k07_image
import k08_observe

FROZEN = {"docs/k07-spec.md": "751236527ad7e7c05a3b8a4a6f8906776f6cbf19e3c7954652171aea769d1cf2",
          "docs/k08-spec.md": "f5526dcaf373c98147344f543282ea07e2f2d023dd56c896baa109ee3b00538d"}
# K0.6's own check_inputs fixes its proof, its specification and the K0.4 and K0.5 tools it uses.
PINS = {
    **FROZEN,
    "proof/k07/trip.s": "c62097c2ab9dbadc87218c9545b1c0c5951882a2562137ba6773673ab74bdb71",
    "proof/k07/trip.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k07/high.ld": "636990f230ae0245b21cd3f618da518bd081c21bbeadec17d4b3db636e82a49a",
    "proof/k07/Image.lean": "3458983b99f127f4cf2cc8155338565bd2f83680ed0da71f58d46a6b27065259",
    "proof/k07/Steps.v": "20afaf490cf5ea4a36cbdd7015c19681c9a58596a0f505ee2f8196d73b2e64bf",
    "proof/k07/Round.v": "85e22958753c3104e3c95effe77d62abb2ab5e3cb1031cc8ab0226aba257ee75",
    "proof/k07/Resumed.v": "0c7513c371847067b697610182ce5fef07546471fef62ffd2ccaa8a63f03dad7",
    "proof/k08/setup.s": "3f1ca7923512afba1d1749df58d37220a169f8c8e7e25e204187ae14b7977c49",
    "proof/k08/setup.ld": "a511051ac512db60bd4954babd686134e1c236909019f5418675b85749885f4d",
    "proof/k08/Decode.v": "57f303da04322fe3df770d08925a5f8a5beca77298aae2aa6779e611c10f9aa9",
    "proof/k08/Certified.v": "d6f40ab18f206e80a00d79a2a32bde252d2e92d13a7b0392835bb5ad6458f109",
    "proof/k08/Observed.v": "9eaf80b3ff1a0ef70bd97fe2024530ac98fe5790af0d09c9402e797d16efd53a",
    "evidence/K0.6.md": "275f4fde09b10347f2f61885f5f8a81fe8c68c1c2405d5ef71ac4e29533427ce",
}
REQUIRED = {"tools/k07.py", "tools/k07_externs.py", "tools/k07_image.py", "tools/k07_verify.py",
            "tools/k08_observe.py", "tools/test_k07_image.py", "tools/test_k07_verify.py", "tools/test_k08_observe.py",
            "evidence/K0.7.md", "evidence/K0.8.md", *PINS}
NAME, TOOLS = "k07", ("cache", "lean", "qemu")
TRIALS = {"K0.7": "tools/k07.py", "K0.8": "tools/k07.py"}
TESTS = ("k07_verify", "k07_image", "k08_observe")
MATCHED = "Proof and QEMU comparison, both controls and the restored replay matched."
# Each phase is one trial: the step it belongs to, its kind and the control it applies. The clean trial is
# the proof and witness of both steps. The last one restores both after their controls.
PHASES = {"proof": ("K0.7", "proof", None), "repeat": ("K0.7", "mutation", "repeat"),
          "exchange": ("K0.8", "mutation", "exchange"), "restore": ("K0.7", "restore", None)}
UNIVERSAL = {
    False: "cd4dcecb7092a04151fdf99bc0b29c48edc6a94faed66b408d24254bf99d8915",
    True: "6e09a82fe75f0f60ffb5829342413e08754993ef060c1e8ec8a67fb77ca0bd18",
}
UNIVERSAL_RESUMED = "ebff20a5d8c94f642590c0c466a54748042df2493d576e501c391a2bb9509c7b"
COMPARISON = {f"build/k08/{name}" for name in ("Traces.v", "Traces.vo", "Observed.v", "Observed.vo")}
# All that the omitted advance may alter. It has no QEMU run, and the last two objects are absent.
CHANGED = {"proof/k07/trip.s", "build/k07/Files.v", "build/k07/Files.vo", "build/k07/Round.vo", "build/k08/Certified.vo",
           "build/universal/Universal.v", "build/universal/Universal.vo", "build/universal/UniversalCheck.vo",
           "build/universal/UniversalRequired.vo", *COMPARISON,
           "build/k07/Resumed.vo", "build/universal/UniversalResumed.vo"}
MODULES = (*universal.PRIOR, *universal.MODULES, "Resumed", "Observed")
EARLIER = ("user_mode_required", *k06.OBLIGATIONS)
COMPARED = (*driver.COMPARED, "recorded_holds", "no_difference", "no_trace_difference")


def preflight(cache, lean, qemu):
    inputs = k06_verify.preflight(cache, lean)
    check_inputs(inputs)
    k08_observe.k04.pin(qemu, k08_observe.QEMU)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing checkpoint inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def dependencies(arguments, control=None):
    """Expected direct dependency classes on the pinned model, after K0.6's."""
    closed = """inside word_value uint_word add_word sub_word extend_word extend_bits aligned_word low_bit
        subset_word ram_region fetchable split_bit window window_side at_ready performs_lift performs_as
        reentrant ecall_encodes after_updated after_app mret_encodes set_x5_encodes read_mepc_encodes
        advance_encodes write_mepc_encodes set_result_encodes own_address_encodes does_set_x5 does_advance
        does_set_result does_own_address count_next first_start start_at start_legal returned_pc at_entered
        at_returned user_side caller_frame resumed_frame always_quiet call_result resumed_last file_layout
        held_word file_words no_mismatch observed_program observed_call_required observed_states_certified
        observed_challenges recorded_holds no_difference no_trace_difference"""
    result = k06_verify.dependencies(arguments, False)
    result.update(dict.fromkeys(closed.split(), set()))
    result["fetches"] = result["user_site"] = {"plat_term_write"}
    result["does_mret"] = {"cancel_reservation"}
    result["does_read_mepc"] = result["does_write_mepc"] = {"get_16_random_bits"}
    result["active"] = result["resumed_instruction"] = set(arguments) - {"valid_reservation"}
    for name in ("call_performs opens retires_call traps_call calls_app calls_finish handler_calls saved_pc_returns "
                 "entry_calls resumed_call round_calls round_trip same_state agrees_with_k06 linked_trips "
                 "linked_resume trip_witness calls_firstn certified_call recorded_runs_certified "
                 "resumed_pc_required").split():
        result[name] = set(arguments)
    result["linked_word_advances"] = set()
    absent = {"repeat": (*driver.OBLIGATIONS, *COMPARED), "exchange": COMPARED}.get(control, ())
    return {name: needed for name, needed in result.items() if name not in absent}


def semantics(raw, sources, model, control):
    externals = k05_externs.inventory(model)
    arguments = [key for key in externals if key not in UNUSED]
    require(len(arguments) == 73, "unexpected K0.3 active external inventory")
    repeat, rejected = control == "repeat", driver.CONTROLS.get(control, ())
    for name in ("Entry", "Trap"):
        driver.witnesses(name, raw[name], repeat)
    rows = driver.witnesses("Round", raw["Round"], repeat)
    result = dict(observations=rows, inhabitants=0, combined_closed=0, exported_arguments={}, verdicts=None)
    if "Observed" in raw:
        result["verdicts"], _ = driver.verdicts(raw["Observed"], control == "exchange")
    for name, theorems in driver.CHECKED.items():
        if name in rejected:
            check = driver.mismatch if name == "Observed" else lambda *rest: driver.rejection(name, *rest)
            check(sources[name], 1, raw[name])
        elif name in raw:
            for theorem in theorems:
                require(k03.checked(raw[name], theorem), f"{name}: missing {theorem}")
    result["direct_reports"] = reports = direct(raw, sources, dependencies(arguments, control),
                                                [name for name in MODULES if name in raw and name not in rejected])
    if control == "exchange":
        return result

    require(driver.witnesses("Universal", raw["Universal"], repeat) == rows, "direct/universal observations")
    proofs = [name for name in reports if name not in (*EARLIER, *driver.OBLIGATIONS, *COMPARED)]
    prior = [name for name in proofs if name in k06_verify.dependencies(arguments, True)]
    closed = len(proofs) + len(externals)
    names = (*k06_externs.EXPORTS, *prior, *universal.EXPORTS[1:], *proofs[len(prior):])
    taken = exports("Universal", raw["Universal"], names, externals, closed)
    for name, bound in universal.bindings(externals).items():
        require(taken[name] == bound, "wrong binding: " + name)
    taken.update(exports("UniversalCheck", raw["UniversalCheck"], ["user_mode_required"], externals, 1))
    taken.update(exports("UniversalRequired", raw["UniversalRequired"], k06.OBLIGATIONS, externals, 2))
    if not repeat:
        taken.update(exports("UniversalResumed", raw["UniversalResumed"], driver.OBLIGATIONS, externals, 2))
    # Tactics add some unused externals. None that a proof depends on may be missing.
    for name in set(reports) - set(COMPARED):
        require(set(reports[name]) <= set(taken[name]), "external not quantified: " + name)
    return result | dict(exported_arguments=taken, combined_closed=closed + 3 + 2 * (not repeat),
                         inhabitants=len(externals))


def audit(run, data, tmp, supervision, cache, lean, qemu, control):
    log = (run / "output.log").read_bytes()
    text = log.decode()
    rejected = driver.CONTROLS.get(control, ())
    require("Traceback" not in text and text.count("Error:") == len(rejected), "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    raw, metadata = stages(log, {name: int(name in rejected) for name in driver.stages(control)},
                           lambda name: driver.command(name, cache, lean, qemu, work))
    image = k07_image.audit_log(raw["image"], lean, cache / k05.ZIG)
    case = image.pop("case")
    require(case == ("repeat" if control == "repeat" else "advance"), f"linked instruction is {case}")
    model = (cache / pins.CHECKED / "rv64d.v").read_bytes()
    linked, traces, recorded = k05_image.linked_from_log(raw["image"]), None, None
    if "observe" in raw:
        runs = k08_observe.audit_log(raw["observe"], qemu, image)
        recorded = sha(k08_observe.traces_source(runs).encode())
        if control == "exchange":
            runs = {name: k08_observe.exchange(run) for name, run in runs.items()}
        traces = k08_observe.traces_source(runs)
    files, generated = driver.sources(linked, traces), {}
    if control != "exchange":
        files.update(universal.generate(model, driver.sources(linked)))
        generated = {"Universal": UNIVERSAL[control == "repeat"], "UniversalCheck": k05_verify.UNIVERSAL_CHECK,
                     "UniversalRequired": k06_verify.UNIVERSAL_REQUIRED, "UniversalResumed": UNIVERSAL_RESUMED}
    ids = identities(text, cache, files, {str(driver.ASSEMBLY): sha(driver.assembly(control == "repeat").encode())},
                     driver.folder, rejected, generated)
    require(ids["build/k07/Files.v"] == image["Files.v"], "compiled input differs from Lean extraction")
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"], case=case,
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), recorded=recorded, harness_seconds=data["finished"]-data["started"],
                stages=metadata, artifacts=image, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(raw, files, model, control))


def compare_all(trials):
    """Both controls against the clean trial, and the restoration of both."""
    compare({"proof": trials["proof"], "mutation": trials["repeat"], "restore": trials["restore"]}, CHANGED,
            ("Round", "Traces", "Observed", "Universal", *driver.CONTROLS["repeat"]),
            (*driver.OBLIGATIONS, *COMPARED), ("image", "observe"))
    require(trials["restore"]["verdicts"] == trials["proof"]["verdicts"], "restore changed verdicts")
    clean, control = trials["proof"], trials["exchange"]
    require(control["workdir"] not in [trials[name]["workdir"] for name in trials if name != "exchange"],
            "reused trial copy")
    for key in ("candidate_sha256", "case", "artifacts", "observations"):
        require(control[key] == clean[key], "exchange changed " + key)
    require(control["recorded"] == clean["recorded"], "exchange changed the recording")
    altered = changes(clean["identities"], control["identities"])
    skipped = {f"build/universal/{name}.v{o}" for name in driver.UNIVERSAL for o in ("", "o")}
    require(altered == {"build/k08/Traces.v", "build/k08/Traces.vo", "build/k08/Observed.vo", *skipped},
            f"unexpected exchange: {sorted(altered)}")
    transcripts = changes(*({s["name"]: s["sha256"] for s in t["stages"]} for t in (clean, control)))
    require(transcripts - {"image", "observe"} == {"Observed", *driver.UNIVERSAL}, "unexpected exchange transcripts")
    require(control["direct_reports"] == {k: v for k, v in clean["direct_reports"].items() if k not in COMPARED},
            "exchange changed direct_reports")


def sequence(verifier, tools, run, names, summary):
    """Run the named phases of a checkpoint verifier, which is this module or a later one with the same constants."""
    inputs = verifier.preflight(*tools)
    private(run)
    summary.update(inputs=inputs, candidate_sha256=candidate(inputs), frozen_requirement_sha256=verifier.FROZEN,
                   base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   tools=list(map(str, tools)), checks={}, trials={}, concurrent_build_jobs=1)
    print(f"candidate {summary['candidate_sha256']} ({len(inputs)} files)", flush=True)
    with tempfile.TemporaryDirectory(prefix=f"{verifier.NAME}-verify-") as tmp_name:
        tmp = Path(tmp_name).resolve()
        require(ROOT not in tmp.parents, "select a TMPDIR outside the checkout")
        cache, *programs = tools
        roots = storage_roots([cache.parent, *(program.parent.parent for program in programs), run.parent, tmp])
        summary["storage_roots"] = list(map(str, roots))
        disk_usage(roots)
        pin_log = auxiliary(run, "pins", [sys.executable, "-I", "-B", "tools/k03_pins.py", str(cache)], tmp, summary)
        require(pin_log == "K0.3 cache verified: 41 pins, SHA-256 "
                "5a5d58f9ab0cbe148ee8b770747c26470f98d03db288199ddfddf97a952281ca\n",
                "unexpected installed pin inventory")
        change = None
        try:
            for name in names:
                step, kind, control = verifier.PHASES[name]
                summary["trials"][name] = result = {}
                if control and change is None:
                    change = time.monotonic()
                argv = [verifier.TRIALS[step], *map(str, tools), *(["--control", control] if control else [])]
                run_phase(argv, run / name, kind, inputs, tmp, roots, float("inf") if change is None else change + 3600,
                          result, lambda *trial: verifier.audit(*trial, *tools, control), step)
                save(run / (name + ".json"), result)
        finally:  # A trial that reaches the limit raises here.
            if change is not None and len(names) > 1:
                summary["change_through_restore_seconds"] = elapsed = time.monotonic() - change
        if names == tuple(verifier.PHASES):
            require(elapsed < 3600, "mutation through restore wall limit")
            verifier.compare_all(summary["trials"])
            harness = auxiliary(run, "check", ["./dev", "check"], tmp, summary)
            require(all(f"test_{module}." in harness for module in verifier.TESTS)
                    and harness.endswith("\nOK\n"), "missing regression tests")
            for step in verifier.TRIALS:
                impact = auxiliary(run, f"impact-{step}", ["./dev", "impact", step], tmp, summary)
                require(impact.startswith(step + ", ") and "K7.11" in impact, "incomplete roadmap impact")
                metrics = auxiliary(run, f"metrics-{step}", ["./dev", "metrics", step], tmp, summary)
                for kind in {kind for owner, kind, _ in verifier.PHASES.values() if owner == step}:
                    outcome = "nonzero" if kind == "mutation" else "zero"
                    count = single(rf"^{kind} {outcome} count=(\d+) total_seconds=[\d.]+$", metrics)
                    require(int(count) > 0, f"missing local metrics {step} {kind}")
        require(snapshot(ROOT) == inputs, "candidate changed during verification")
        summary["final_storage_kib"] = disk_usage(roots)
        summary["verifier_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        require(0 < summary["verifier_rss_bytes"] < RSS_LIMIT, "verifier RSS")


def main(verifier):
    parser = argparse.ArgumentParser(description=verifier.__doc__)
    for tool in verifier.TOOLS:
        parser.add_argument(tool, type=Path)
    parser.add_argument("--phase", choices=verifier.PHASES, help="run and audit this one trial, without any other check")
    args = parser.parse_args()
    names = (args.phase,) if args.phase else tuple(verifier.PHASES)
    tools = [getattr(args, tool) for tool in verifier.TOOLS]
    os.umask(0o077)
    verifier.preflight(*tools)
    prefix = f"phase-{verifier.NAME}-{args.phase}-" if args.phase else f"verify-{verifier.NAME}-"
    archive = Path(tempfile.mkdtemp(prefix=prefix, dir=ROOT / ".evidence"))
    print(f"evidence {archive}", flush=True)
    summary = dict(schema=f"{verifier.NAME}-checkpoint-verification-v1", status="incomplete", trial_kinds=names)
    if not args.phase:
        summary["obligations"] = {"witness": "proof", "proof": "proof", "restore": "restore", "replay": "restore",
                                  **{f"{step} control {name}" if control else f"{step} {kind}": name
                                     for name, (step, kind, control) in verifier.PHASES.items()}}
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, k03.interrupted)
    try:
        sequence(verifier, tools, archive, names, summary)
        summary["status"] = "one trial matched" if args.phase else "matched"
    except (Exception, KeyboardInterrupt) as exc:
        summary.update(status="failed", error=f"{type(exc).__name__}: {exc}")
        raise
    finally:
        save(archive / "summary.json", summary)
    print(f"One {args.phase} trial matched. This is not a full replay." if args.phase else verifier.MATCHED)
    print(archive / "summary.json", digest(archive / "summary.json"))


if __name__ == "__main__":
    try:
        main(sys.modules[__name__])
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.7-K0.8 verification failed: {exc}")
