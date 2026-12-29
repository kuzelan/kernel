"""From the checkout root: python3 -I -B tools/k06_verify.py CACHE LEAN [--phase NAME]."""

import argparse
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import ROOT, digest, packet, plan, require, snapshot
from dev_handoff import candidate, regular, trial_result, unique_object
import k03
import k03_pins as pins
from k03_verify import RSS_LIMIT, UNUSED, disk_usage, sha, single, storage_roots, supervise
import k05
import k05_externs
import k05_image
import k05_verify
from k05_verify import CLOSED, PHASES, auxiliary, private, resources, save
import k06 as driver
import k06_externs as universal
import k06_image

FROZEN = "e18ac5c26b819c5f97c4eda459655cb5f806aed0005b8c6701bb05cc20569ae6"
# K0.5's own preflight fixes its proof, its specification and the K0.3 and K0.4 tools it uses.
PINS = {
    "docs/k06-spec.md": FROZEN,
    "proof/k06/trap.s": "b09a919ec81a70429162c420ef348533d2ad1f8d8a911029aeb7b9bb9ac1a993",
    "proof/k06/trap.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k06/Image.lean": "9055bf4c3470fc848f500bdbc46394406c3ff4156f12422e5e3172aafc00aeeb",
    "proof/k06/Replies.v": "6f974e6591d28a482d71655c104edca45fd4bd0bfb39a6538b57db033801c33b",
    "proof/k06/Trap.v": "7474303ac08baa85b2807c524b8a856145d34c9fbc48cfd201bab4afe4933b06",
    "proof/k06/Required.v": "9d239744fce006086e4cff878058901f0ff4b251b93701a5dbec922ccdad1c68",
    "tools/k04.py": "91f5c72dcc577c3b804ca8cb363d76b9ba0df85a0a730f24d7468cc69837a405",
    "tools/k05.py": "00c57a815305b2048ac705281173773712d5ba1c0a2d1874afcf51175acd1e08",
    "tools/k05_externs.py": "69b7cf19097ee1db0912c248a6870a95e3a3c01de7b490b73aa55527937e163e",
    "tools/k05_image.py": "1fa81158f31e3eb0b45a571f9f311ebff937a26f8359e4fa8f6cf46ca0923fa1",
    "tools/k05_verify.py": "c21dbf438a8d39fa781e57a64ac4a4dc97aa2810f589f2ec859a938b9c34823d",
    "evidence/K0.3.md": "a21381ce16728358b34d7c4f2cd78562ce3e5133384d3730e1862b8e009f63eb",
    "evidence/K0.5.md": "cc1b3b2f244b23cd10824f10bc905c0a85371ed4e44e6b2c4e908c2755dade85",
}
REQUIRED = {"tools/k06.py", "tools/k06_externs.py", "tools/k06_image.py", "tools/k06_verify.py",
            "tools/test_k06_image.py", "tools/test_k06_verify.py", "evidence/K0.6.md", *PINS}
UNIVERSAL = {
    False: "3a089f0afd7bf89854c34e410aee1b11ebf1648e54782f875ecf941f3cfe01e6",
    True: "8ea1b1fd0fb5fc5575b37f5d278349fdbab5bc13908aa5c010333757b3de89af",
}
UNIVERSAL_REQUIRED = "2e837c33cdfc325377b771df30225f42f57bb0eb2783426d1e16b382b399cee4"
# All that the changed instruction may alter. The last two objects are absent.
CHANGED = {"proof/k06/trap.s", "build/k06/Bytes.v", "build/k06/Bytes.vo", "build/k06/Trap.vo",
           "build/universal/Universal.v", "build/universal/Universal.vo", "build/universal/UniversalCheck.vo",
           "build/k06/Required.vo", "build/universal/UniversalRequired.vo"}
MODULES = (*k05_externs.MODULES, *universal.MODULES, "Required")


def preflight(cache, lean):
    inputs = k05_verify.preflight(cache, lean)
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing K0.6 inputs: {REQUIRED - inputs.keys()}")
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def record(run, kind, argv, inputs, status, step="K0.6"):
    private(run)
    for filename in ("packet.md", "trial.json", "output.log"):
        file = run / filename
        regular(file)
        require(file.stat().st_mode & 0o777 == 0o600, f"private evidence required: {filename}")
    path = run / "trial.json"
    data = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    trial_result(path, data, step)
    require(data["kind"] == kind and data["argv"] == argv and data["python"] == sys.version
            and data["exit_code"] == status == int(kind == "mutation"), "trial identity or exit")
    require(candidate(data["inputs"]) == candidate(inputs), "changed trial inputs")
    require((run / "packet.md").read_bytes() == packet(plan(ROOT), step).encode(), "wrong packet")
    require(0 < data["finished"] - data["started"] < 1800, "trial time limit")
    return data


def stages(log, statuses, command):
    """Parse k03.Trial records in the order of statuses, with the full command, boundaries, status and data."""
    raw, metadata, end = {}, [], 0
    pattern = rb"^(\w+) exit=(-?\d+) seconds=(\d+\.\d{6}) log_bytes=(\d+) sha256=([a-f0-9]{64})$"
    for match in re.finditer(pattern, log, re.M):
        name = match[1].decode()
        status, seconds, size = int(match[2]), float(match[3]), int(match[4])
        start = match.start() - size
        require(name in statuses and name not in raw and start >= end, "unexpected stage or size")
        folder, argv = command(name)
        line = f"cwd={folder} " + " ".join(map(str, argv))
        headers = log[end:start].decode().splitlines()
        require(headers and headers[-1] == line and not any(h.startswith("cwd=") for h in headers[:-1]),
                f"{name}: missing or wrong command")
        output = log[start:match.start()]
        require(sha(output) == match[5].decode() and 0 < seconds < 1800, f"{name}: stage digest or timing")
        require(status == statuses[name], f"{name}: unexpected exit {status}")
        raw[name] = output.decode()
        metadata.append(dict(name=name, command=line, exit_code=status, seconds=seconds, size=size,
                             sha256=sha(output)))
        end = match.end()
    require(tuple(raw) == tuple(statuses) and not re.search(rb"^cwd=", log[end:], re.M), "incomplete stage sequence")
    return raw, metadata


def identities(log, cache, sources, assembly, folder_of, rejected, generated):
    """Require exactly the pinned tools, the assembly, each source and each object that was not rejected."""
    ids = {}
    for pin, name in re.findall(r"^([a-f0-9]{64}) (.+)$", log, re.M):
        require(name not in ids, "duplicate artifact: " + name)
        ids[name] = pin
    expected = {sys.executable: digest(Path(sys.executable)), **assembly}
    for name in ("bin/rocq", "lib/coq", "lib/rocq-runtime"):
        key = pins.SWITCH / name
        expected[str(cache / key)] = (pins.FILES | pins.TREES)[key]
    for base, names in ((pins.GENERATED, "rv64d.v"), (pins.CHECKED, "Config.v Config.vo")):
        for name in ("config.json", "riscv_extras.v", "rv64d_types.v", *names.split()):
            expected[str(cache / base / name)] = pins.FILES[base / name]
    for folder, names in ((k05.MODEL, "rv64d.v rv64d.glob riscv_extras.vo rv64d_types.vo rv64d.vo"),
                          (k05.COMBINED, "riscv_extras.vo rv64d_types.vo")):
        for name in names.split():
            expected[str(folder / name)] = pins.FILES[pins.CHECKED / name]
    for name, source in sources.items():
        path = folder_of(name) / (name + ".v")
        expected[str(path)] = sha(source.encode())
        if name not in rejected:
            obj = str(path.with_suffix(".vo"))
            expected[obj] = k03.CONFIG_VO if name == "Config" else ids.get(obj)
    require(ids == expected, "wrong pinned or generated artifacts")
    require(all(ids[f"build/universal/{name}.v"] == pin for name, pin in generated.items()),
            "changed universal proof or obligations")
    return ids


def dependencies(arguments, mutate):
    """Expected direct dependency classes on the pinned model, after K0.5's."""
    closed = """ram_fetch_exact exec_bind carry_reply carry respond_exact exec_only only_bound only_unique
        exec_complete performs_finished respond_updates updated_app writes_app buses_app exec_performs
        performs_done performs_read performs_write performs_fetch performs_bind performs_nested
        performs_after decoded_case decoded_csrrw concat_sum interrupt_cleared code_written direct_vector
        saved_family handler_saves saved_values prefix_read prefix_write delivered retires quiet
        updated_elsewhere updated_frame trap_frames carried counted layout placed_word placement"""
    result = k05_verify.dependencies(arguments, False)
    result.update(dict.fromkeys(closed.split(), set()))
    result["site_call"] = result["site_vector"] = {"plat_term_write"}
    result["active_trap"] = result["active_csrrw"] = set(arguments) - {"valid_reservation"}
    for name in ("before_active cut_performs cut_trap call_trap cut_csrrw call_csrrw and_then_performs "
                 "pair_performs through_entry through_handler linked_image linked_entry trap_witness").split():
        result[name] = set(arguments)
    if not mutate:
        result.update(ecall_cause_required=set(arguments), linked_word_is_ecall=set())
    return result


def direct(raw, sources, required, modules):
    reports = {}
    for module in modules:
        text = sources[module]
        names = k05_externs.reports(text)
        proofs = re.findall(r"\b(?:Theorem|Lemma|Corollary|Proposition|Fact|Example|Remark)\s+(\w+)", text)
        require(set(proofs) <= set(names), f"{module}: unreported proofs {set(proofs) - set(names)}")
        parts = re.split(r"^(Axioms:|Closed under the global context)\n", raw[module], flags=re.M)
        require(len(parts) == len(names)*2 + 1, f"{module}: incomplete direct assumptions")
        for name, heading, body in zip(names, parts[1::2], parts[2::2], strict=True):
            axioms = re.findall(r"^([\w'.]+) :", body, re.M)
            require(name not in reports and len(set(axioms)) == len(axioms)
                    and (heading == CLOSED) == (not axioms) and set(axioms) == required.get(name),
                    f"{module}/{name}: unknown, duplicate or missing assumptions")
            reports[name] = axioms
    require(required.keys() == reports.keys(), "missing direct proof reports")
    return reports


def exports(name, output, constants, externals, count):
    """Return the externals each closed constant takes. They come first, in the model's order."""
    require("Axioms:" not in output and output.splitlines().count(CLOSED) == count,
            f"{name}: incomplete closed reports")
    require(re.findall(r"^Expands to: Constant ([\w.]+)$", output, re.M)
            == [f"Riscv.{name}.{key}" for key in constants], f"{name}: missing exports")
    result = {}
    for key in constants:
        # Rocq prints no such line for a constant without any arguments.
        lines = re.findall(rf"^Arguments {key}\b(.*(?:\n  .*)*)", output, re.M)
        words = re.findall(r"[\w']+", re.sub(r"%\w+", "", " ".join(lines)))
        result[key] = [word for word in words if word in externals]
        require(words[:len(result[key])] == result[key] == [e for e in externals if e in result[key]],
                "unexpected exported arguments: " + key)
    return result


def semantics(raw, sources, model, mutate):
    externals = k05_externs.inventory(model)
    arguments = [key for key in externals if key not in UNUSED]
    require(len(arguments) == 73, "unexpected K0.3 active external inventory")
    driver.witnesses("Entry", raw["Entry"], mutate)
    rows = driver.witnesses("Trap", raw["Trap"], mutate)
    require(driver.witnesses("Universal", raw["Universal"], mutate) == rows, "direct/universal observations")
    for name, theorems in driver.CHECKED.items():
        if mutate and name in driver.CONTROLS:
            driver.rejection(name, sources[name], 1, raw[name])
            continue
        for theorem in theorems:
            require(k03.checked(raw[name], theorem), f"{name}: missing {theorem}")
    reports = direct(raw, sources, dependencies(arguments, mutate), MODULES[:-1] if mutate else MODULES)
    proofs = [name for name in reports if name not in ("user_mode_required", *driver.OBLIGATIONS)]
    closed = len(proofs) + len(externals)
    taken = exports("Universal", raw["Universal"], (*universal.EXPORTS, *proofs), externals, closed)
    for name, bound in universal.bindings(externals).items():
        require(taken[name] == bound, "wrong binding: " + name)
    taken.update(exports("UniversalCheck", raw["UniversalCheck"], ["user_mode_required"], externals, 1))
    if not mutate:
        taken.update(exports("UniversalRequired", raw["UniversalRequired"], driver.OBLIGATIONS, externals, 2))
    # Tactics add some unused externals. None that a proof depends on may be missing.
    for name, needed in reports.items():
        require(set(needed) <= set(taken[name]), "external not quantified: " + name)
    return dict(observations=rows, direct_reports=reports, exported_arguments=taken,
                combined_closed=closed + 1 + 2 * (not mutate), inhabitants=len(externals))


def audit(run, data, tmp, cache, lean, supervision):
    log = (run / "output.log").read_bytes()
    text = log.decode()
    mutate = data["kind"] == "mutation"
    require("Traceback" not in text and text.count("Error:") == 2 * mutate, "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    rejected = driver.CONTROLS if mutate else ()
    raw, metadata = stages(log, {name: int(name in rejected) for name in driver.STAGES},
                           lambda name: driver.command(name, cache, lean, work))
    image = k06_image.audit_log(raw["image"], lean, cache / k05.ZIG)
    case = image.pop("case")
    require(case == ("illegal" if mutate else "ecall"), f"linked instruction is {case}")
    files = driver.sources(k05_image.linked_from_log(raw["image"]))
    model = (cache / pins.CHECKED / "rv64d.v").read_bytes()
    files.update(universal.generate(model, files))
    ids = identities(text, cache, files, {str(driver.ASSEMBLY): sha(driver.assembly(mutate).encode())},
                     driver.folder, rejected, {
                         "Universal": UNIVERSAL[mutate], "UniversalCheck": k05_verify.UNIVERSAL_CHECK,
                         "UniversalRequired": UNIVERSAL_REQUIRED})
    require(ids["build/k06/Bytes.v"] == image["Bytes.v"], "compiled input differs from Lean extraction")
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"], case=case,
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), harness_seconds=data["finished"]-data["started"],
                stages=metadata, artifacts=image, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(raw, files, model, mutate))


def run_phase(argv, archive, name, inputs, tmp, roots, deadline, report, check, step="K0.6"):
    """Run one trial of argv in a fresh copy. check audits it and returns its results."""
    require(snapshot(ROOT) == inputs, "candidate changed before trial")
    archive.mkdir(mode=0o700)
    wrapper = archive / "wrapper.log"
    argv = ["/usr/bin/time", "-l", "python3", "-I", "-B", *argv]
    cmd = ["./dev", "trial", step, name, "--", *argv]
    prefix = f"{step}-{name}-"
    evidence = ROOT / ".evidence"
    prior = set(evidence.glob(prefix + "*"))
    report.update(kind=name, argv=argv, candidate_sha256=candidate(inputs), supervision={})
    print(f"{name} ...", flush=True)
    status = supervise(cmd, tmp, roots, wrapper, deadline, report["supervision"])
    wrapper_log = wrapper.read_text()
    run = Path(single(r"^Local trial only\. Inspect (.+)$", wrapper_log))
    require(run.parent == evidence and run.name.startswith(prefix)
            and set(evidence.glob(prefix + "*")) - prior == {run}, "expected one new trial")
    report.update(run=run.name, wrapper_sha256=digest(wrapper))
    require(wrapper_log == f"Local trial only. Inspect {run}\nProcess exit {status}. "
            "Inspect the semantic outcome separately.\n", "unexpected wrapper outcome")
    data = record(run, name, argv, inputs, status, step)
    report.update(check(run, data, tmp, report["supervision"]))
    require(snapshot(ROOT) == inputs, "candidate changed during trial")
    print(f"{run.name} exit {status}, {report['case']}, {report['combined_closed']} universal reports closed, "
          f"{report['supervision']['outer_seconds']:.1f}s", flush=True)


def changes(before, after):
    return {name for name in before.keys() | after.keys() if before.get(name) != after.get(name)}


def compare(trials, changed=CHANGED, outputs=("Trap", "Universal", *driver.CONTROLS), obligations=driver.OBLIGATIONS,
            timed=("image",)):
    baseline = trials["proof"]
    require(len({t["workdir"] for t in trials.values()}) == len(trials), "reused trial copy")
    for name in ("mutation", "restore"):
        actual = trials[name]
        for key in ("candidate_sha256", "packet_sha256"):
            require(actual[key] == baseline[key], "changed " + key)
        altered = changes(baseline["identities"], actual["identities"])
        transcripts = changes(*({s["name"]: s["sha256"] for s in t["stages"]} for t in (baseline, actual)))
        transcripts -= set(timed)  # these print times and are independently checked for each run
        if name == "restore":
            for key in ("case", "artifacts", "observations", "direct_reports", "exported_arguments",
                        "combined_closed"):
                require(actual[key] == baseline[key], "restore changed " + key)
            require(not altered, f"restore changed {sorted(altered)}")
            require(not transcripts, f"restore changed transcripts {sorted(transcripts)}")
        else:
            require(altered == changed, f"unexpected mutation: {sorted(altered ^ changed)}")
            require(changes(baseline["artifacts"], actual["artifacts"]) == baseline["artifacts"].keys(),
                    "unexpected image artifacts")
            for key in ("direct_reports", "exported_arguments"):
                required = {k: v for k, v in baseline[key].items() if k not in obligations}
                require(actual[key] == required, "mutation changed " + key)
            require(transcripts == set(outputs),
                    f"unexpected mutation transcripts: {sorted(transcripts)}")


def sequence(cache, lean, run, names, summary):
    inputs = preflight(cache, lean)
    private(run)
    summary.update(inputs=inputs, candidate_sha256=candidate(inputs), frozen_requirement_sha256=FROZEN,
                   base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   cache=str(cache), lean=str(lean), checks={}, trials={}, concurrent_build_jobs=1)
    print(f"candidate {summary['candidate_sha256']} ({len(inputs)} files)", flush=True)
    with tempfile.TemporaryDirectory(prefix="k06-verify-") as tmp_name:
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
            argv = ["tools/k06.py", str(cache), str(lean), *["--illegal"] * (name == "mutation")]
            run_phase(argv, run / name, name, inputs, tmp, roots, deadline, result,
                      lambda run, data, tmp, supervision: audit(run, data, tmp, cache, lean, supervision))
            save(run / (name + ".json"), result)
        if names == PHASES:
            elapsed = time.monotonic() - change
            require(elapsed < 3600, "mutation through restore wall limit")
            summary["change_through_restore_seconds"] = elapsed
            compare(summary["trials"])
            harness = auxiliary(run, "check", ["./dev", "check"], tmp, summary)
            require(all(f"test_k06_{module}." in harness for module in ("verify", "image"))
                    and harness.endswith("\nOK\n"), "missing regression tests")
            impact = auxiliary(run, "impact", ["./dev", "impact", "K0.6"], tmp, summary)
            require(impact.startswith("K0.6, ") and "K7.11" in impact, "incomplete roadmap impact")
            metrics = auxiliary(run, "metrics", ["./dev", "metrics", "K0.6"], tmp, summary)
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
    prefix = f"phase-k06-{args.phase}-" if args.phase else "verify-k06-"
    archive = Path(tempfile.mkdtemp(prefix=prefix, dir=ROOT / ".evidence"))
    print(f"evidence {archive}", flush=True)
    summary = dict(schema="k06-verification-v1", status="incomplete", trial_kinds=names)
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
          "Proof with witness, illegal-instruction control and restored replay matched.")
    print(archive / "summary.json", digest(archive / "summary.json"))


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.6 verification failed: {exc}")
