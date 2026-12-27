"""From the checkout root: python3 -I -B tools/k07_verify.py CACHE LEAN [--phase NAME]."""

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
from k03_verify import RSS_LIMIT, UNUSED, disk_usage, single, storage_roots
import k05
import k05_externs
import k05_image
import k05_verify
from k05_verify import PHASES, auxiliary, private, resources, save
import k06
import k06_externs
import k06_verify
from k06_verify import compare, direct, exports, identities, run_phase, stages
import k07 as driver
import k07_externs as universal
import k07_image

FROZEN = "751236527ad7e7c05a3b8a4a6f8906776f6cbf19e3c7954652171aea769d1cf2"
# K0.6's own check_inputs fixes its proof, its specification and the K0.4 and K0.5 tools it uses.
PINS = {
    "docs/k07-spec.md": FROZEN,
    "proof/k07/trip.s": "c62097c2ab9dbadc87218c9545b1c0c5951882a2562137ba6773673ab74bdb71",
    "proof/k07/trip.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k07/high.ld": "636990f230ae0245b21cd3f618da518bd081c21bbeadec17d4b3db636e82a49a",
    "proof/k07/Image.lean": "3458983b99f127f4cf2cc8155338565bd2f83680ed0da71f58d46a6b27065259",
    "proof/k07/Steps.v": "20afaf490cf5ea4a36cbdd7015c19681c9a58596a0f505ee2f8196d73b2e64bf",
    "proof/k07/Round.v": "85e22958753c3104e3c95effe77d62abb2ab5e3cb1031cc8ab0226aba257ee75",
    "proof/k07/Resumed.v": "0c7513c371847067b697610182ce5fef07546471fef62ffd2ccaa8a63f03dad7",
    "evidence/K0.6.md": "275f4fde09b10347f2f61885f5f8a81fe8c68c1c2405d5ef71ac4e29533427ce",
}
REQUIRED = {"tools/k07.py", "tools/k07_externs.py", "tools/k07_image.py", "tools/k07_verify.py",
            "tools/test_k07_image.py", "tools/test_k07_verify.py", "evidence/K0.7.md", *PINS}
UNIVERSAL = {
    False: "cc9f3c3979d8d1ebe1a6d42e95accfe81807306220667ea63453a85a61744a54",
    True: "5c52a38bfebf8ee5242f0fa3a599e77a39ab053d1e4f72bf82c66210ee53ce8e",
}
UNIVERSAL_RESUMED = "ebff20a5d8c94f642590c0c466a54748042df2493d576e501c391a2bb9509c7b"
# All that the omitted advance may alter. The last two objects are absent.
CHANGED = {"proof/k07/trip.s", "build/k07/Files.v", "build/k07/Files.vo", "build/k07/Round.vo",
           "build/universal/Universal.v", "build/universal/Universal.vo", "build/universal/UniversalCheck.vo",
           "build/universal/UniversalRequired.vo", "build/k07/Resumed.vo", "build/universal/UniversalResumed.vo"}
MODULES = (*k05_externs.MODULES, *k06_externs.MODULES, "Required", *universal.MODULES, "Resumed")
EARLIER = ("user_mode_required", *k06.OBLIGATIONS)


def preflight(cache, lean):
    inputs = k06_verify.preflight(cache, lean)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing K0.7 inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def dependencies(arguments, mutate):
    """Expected direct dependency classes on the pinned model, after K0.6's."""
    closed = """inside word_value uint_word add_word sub_word extend_word extend_bits aligned_word low_bit
        subset_word ram_region fetchable split_bit window window_side at_ready performs_lift performs_as
        reentrant ecall_encodes after_updated after_app mret_encodes set_x5_encodes read_mepc_encodes
        advance_encodes write_mepc_encodes set_result_encodes own_address_encodes does_set_x5 does_advance
        does_set_result does_own_address count_next first_start start_at start_legal returned_pc at_entered
        at_returned user_side caller_frame resumed_frame always_quiet call_result resumed_last file_layout
        held_word file_words"""
    result = k06_verify.dependencies(arguments, False)
    result.update(dict.fromkeys(closed.split(), set()))
    result["fetches"] = result["user_site"] = {"plat_term_write"}
    result["does_mret"] = {"cancel_reservation"}
    result["does_read_mepc"] = result["does_write_mepc"] = {"get_16_random_bits"}
    result["active"] = result["resumed_instruction"] = set(arguments) - {"valid_reservation"}
    for name in ("call_performs opens retires_call traps_call calls_app calls_finish handler_calls saved_pc_returns "
                 "entry_calls resumed_call round_calls round_trip same_state agrees_with_k06 linked_trips "
                 "linked_resume trip_witness").split():
        result[name] = set(arguments)
    if not mutate:
        result.update(resumed_pc_required=set(arguments), linked_word_advances=set())
    return result


def semantics(raw, sources, model, mutate):
    externals = k05_externs.inventory(model)
    arguments = [key for key in externals if key not in UNUSED]
    require(len(arguments) == 73, "unexpected K0.3 active external inventory")
    for name in ("Entry", "Trap"):
        driver.witnesses(name, raw[name], mutate)
    rows = driver.witnesses("Round", raw["Round"], mutate)
    require(driver.witnesses("Universal", raw["Universal"], mutate) == rows, "direct/universal observations")
    for name, theorems in driver.CHECKED.items():
        if mutate and name in driver.CONTROLS:
            driver.rejection(name, sources[name], 1, raw[name])
            continue
        for theorem in theorems:
            require(k03.checked(raw[name], theorem), f"{name}: missing {theorem}")
    reports = direct(raw, sources, dependencies(arguments, mutate), MODULES[:-1] if mutate else MODULES)
    proofs = [name for name in reports if name not in (*EARLIER, *driver.OBLIGATIONS)]
    prior = [name for name in proofs if name in k06_verify.dependencies(arguments, True)]
    closed = len(proofs) + len(externals)
    names = (*k06_externs.EXPORTS, *prior, *universal.EXPORTS[1:], *proofs[len(prior):])
    taken = exports("Universal", raw["Universal"], names, externals, closed)
    for name, bound in universal.bindings(externals).items():
        require(taken[name] == bound, "wrong binding: " + name)
    taken.update(exports("UniversalCheck", raw["UniversalCheck"], ["user_mode_required"], externals, 1))
    taken.update(exports("UniversalRequired", raw["UniversalRequired"], k06.OBLIGATIONS, externals, 2))
    if not mutate:
        taken.update(exports("UniversalResumed", raw["UniversalResumed"], driver.OBLIGATIONS, externals, 2))
    # Tactics add some unused externals. None that a proof depends on may be missing.
    for name, needed in reports.items():
        require(set(needed) <= set(taken[name]), "external not quantified: " + name)
    return dict(observations=rows, direct_reports=reports, exported_arguments=taken,
                combined_closed=closed + 3 + 2 * (not mutate), inhabitants=len(externals))


def audit(run, data, tmp, supervision, cache, lean):
    log = (run / "output.log").read_bytes()
    text = log.decode()
    mutate = data["kind"] == "mutation"
    require("Traceback" not in text and text.count("Error:") == 2 * mutate, "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    raw, metadata = stages(log, cache, lean, work, mutate, driver)
    image = k07_image.audit_log(raw["image"], lean, cache / k05.ZIG)
    case = image.pop("case")
    require(case == ("repeat" if mutate else "advance"), f"linked instruction is {case}")
    files = driver.sources(k05_image.linked_from_log(raw["image"]))
    model = (cache / pins.CHECKED / "rv64d.v").read_bytes()
    files.update(universal.generate(model, files))
    ids = identities(text, cache, files, mutate, driver, {
        "Universal": UNIVERSAL[mutate], "UniversalCheck": k05_verify.UNIVERSAL_CHECK,
        "UniversalRequired": k06_verify.UNIVERSAL_REQUIRED, "UniversalResumed": UNIVERSAL_RESUMED})
    require(ids["build/k07/Files.v"] == image["Files.v"], "compiled input differs from Lean extraction")
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"], case=case,
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), harness_seconds=data["finished"]-data["started"],
                stages=metadata, artifacts=image, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(raw, files, model, mutate))


def sequence(cache, lean, run, names, summary):
    inputs = preflight(cache, lean)
    private(run)
    summary.update(inputs=inputs, candidate_sha256=candidate(inputs), frozen_requirement_sha256=FROZEN,
                   base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   cache=str(cache), lean=str(lean), checks={}, trials={}, concurrent_build_jobs=1)
    print(f"candidate {summary['candidate_sha256']} ({len(inputs)} files)", flush=True)
    with tempfile.TemporaryDirectory(prefix="k07-verify-") as tmp_name:
        tmp = Path(tmp_name).resolve()
        require(ROOT not in tmp.parents, "select a TMPDIR outside the checkout")
        roots = storage_roots([cache.parent, lean.parent.parent, run.parent, tmp])
        summary["storage_roots"] = list(map(str, roots))
        disk_usage(roots)
        pin_log = auxiliary(run, "pins", [sys.executable, "-I", "-B", "tools/k03_pins.py", str(cache)], tmp, summary)
        require(pin_log == "K0.3 cache verified: 41 pins, SHA-256 "
                "5a5d58f9ab0cbe148ee8b770747c26470f98d03db288199ddfddf97a952281ca\n",
                "unexpected installed pin inventory")
        deadline = float("inf")
        for name in names:
            summary["trials"][name] = result = {}
            if name == "mutation":
                change = time.monotonic()
                deadline = change + 3600
            argv = ["tools/k07.py", str(cache), str(lean), *["--repeat"] * (name == "mutation")]
            run_phase(argv, run / name, name, inputs, tmp, roots, deadline, result,
                      lambda *trial: audit(*trial, cache, lean), "K0.7")
            save(run / (name + ".json"), result)
        if names == PHASES:
            elapsed = time.monotonic() - change
            require(elapsed < 3600, "mutation through restore wall limit")
            summary["change_through_restore_seconds"] = elapsed
            compare(summary["trials"], CHANGED, "Round", driver)
            harness = auxiliary(run, "check", ["./dev", "check"], tmp, summary)
            require(all(f"test_k07_{module}." in harness for module in ("verify", "image"))
                    and harness.endswith("\nOK\n"), "missing regression tests")
            impact = auxiliary(run, "impact", ["./dev", "impact", "K0.7"], tmp, summary)
            require(impact.startswith("K0.7, ") and "K7.11" in impact, "incomplete roadmap impact")
            metrics = auxiliary(run, "metrics", ["./dev", "metrics", "K0.7"], tmp, summary)
            for name in PHASES:
                outcome = "nonzero" if name == "mutation" else "zero"
                count = single(rf"^{name} {outcome} count=(\d+) total_seconds=[\d.]+$", metrics)
                require(int(count) > 0, "missing local metrics " + name)
        require(snapshot(ROOT) == inputs, "candidate changed during verification")
        summary["final_storage_kib"] = disk_usage(roots)
        summary["verifier_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        require(0 < summary["verifier_rss_bytes"] < RSS_LIMIT, "verifier RSS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--phase", choices=PHASES, help="run and audit this one trial, without any other check")
    args = parser.parse_args()
    names = (args.phase,) if args.phase else PHASES
    os.umask(0o077)
    preflight(args.cache, args.lean)
    prefix = f"phase-k07-{args.phase}-" if args.phase else "verify-k07-"
    archive = Path(tempfile.mkdtemp(prefix=prefix, dir=ROOT / ".evidence"))
    print(f"evidence {archive}", flush=True)
    summary = dict(schema="k07-verification-v1", status="incomplete", trial_kinds=names)
    if not args.phase:
        summary["obligations"] = dict(witness="proof", proof="proof", mutation="mutation",
                                      restore="restore", replay="restore")
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, k03.interrupted)
    try:
        sequence(args.cache, args.lean, archive, names, summary)
        summary["status"] = "one trial matched" if args.phase else "matched"
    except (Exception, KeyboardInterrupt) as exc:
        summary.update(status="failed", error=f"{type(exc).__name__}: {exc}")
        raise
    finally:
        save(archive / "summary.json", summary)
    print(f"One {args.phase} trial matched. This is not a full replay." if args.phase else
          "Proof with witness, omitted-advance control and restored replay matched.")
    print(archive / "summary.json", digest(archive / "summary.json"))


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.7 verification failed: {exc}")
