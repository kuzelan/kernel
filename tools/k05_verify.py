"""From the checkout root: python3 -I -B tools/k05_verify.py CACHE LEAN."""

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
from k03_verify import (DISK_LIMIT, RSS_LIMIT, UNUSED, disk_usage, sha, single,
                        storage_roots, supervise)
import k04_verify
import k05 as driver
import k05_externs as universal

FROZEN = "7889cf04f6fecfbb0c95076f054d5a7cbc279da2797288bf4776d7d4d4d886db"
PHASES = ("proof", "mutation", "restore")
PINS = {
    "tools/k03.py": "8a719dfcf4039d4575130ddd3aa8f725e3afb14588b89659826b617db8a440b8",
    "tools/k03_pins.py": "b90f64c806b577490b5caa011ec7b4c6e4622e27f0ba0eb7f0782c146393b677",
    "tools/k03_verify.py": "0256c609a5377c1d7843597fb1e5e0679ea91d5d003ba3898972637e700103bc",
    "tools/k03_externs.py": "02470714d8830dc98fa37f3e01474b8372ca5b0e4c8ef8aa96c2365853bb73a3",
    "tools/k04_verify.py": "26f822931cbda4a7189b613357c2a4221e3ff1b4e3b1d84531ffcaddf48f78de",
    "proof/k03/Config.v": k03.CONFIG,
    "proof/k05/Effects.v": "568a105daba15234d570a53b32377a9aa44d68bde7ccde34e691346842c5054b",
    "proof/k05/Fixture.v": "74f40042c334d24900c04d7b558f1c69cea962b5068521c10023bc3ac4235ed3",
    "proof/k05/Entry.v": "9b5bfa25837dec2a01cfad121aa35662246afda47005538b67b3eb94c4e4d5a9",
    "proof/k05/Check.v": "91195ed68a211d2d525f342c675d92edba2c3a3fe14a74794efef9793ce5fbc3",
    "proof/k05/Image.lean": "766637372b58b6df61123a9c8f0e46b20223d6c62a792cfcc86d49a7820a876c",
    "proof/k05/entry.ld": "d3ab6b0e955967ca0e477d6beee6c032f747c784d7e794b0c496f5c37a9e5c62",
    "proof/k05/entry.s": "48dfba3100b7cd5b35a897e56c654fe2721cc9b70d9c0799aa30f4fee99c1003",
    "docs/contract.md": "f4102bbc57ab0956a9151073427eeb7b37baa70807e1c27bf8f9468106367c30",
    "docs/k02-profile.md": "fb01e3b9df4b2c5c6fbc18ac3d01bc35f4616c9c3e6c11bf6d392dc591548ea7",
    "docs/k03-sail.md": "8dab28ca9845bb550b84c31c77d056c9991f8ed2f016be611ba8204f838bcb3b",
    "evidence/K0.4.md": "da4d44ddc63e7e9f6800ee2db8b4370e0701b51e59bd3bc8525558d6c7d6a22f",
}
REQUIRED = {"tools/k05.py", "tools/k05_verify.py", "tools/k05_externs.py", "tools/k05_image.py",
            "tools/test_k05_verify.py", "tools/test_k05_image.py", "evidence/K0.5.md",
            *PINS, "docs/k05-spec.md"}
UNIVERSAL = {
    False: "4b1b9f41791f222b05554899656bc1b423feb6edfd2eb464bb677e9b9cb9f8db",
    True: "7651c99a9eef760eb597205d2b0d6c18f010d22679ac5674d311a20d856e4674",
}
UNIVERSAL_CHECK = "e936ad4a5712223dca73b049b3353ee64d38ee170ace1043f2808b0a2369df84"
CLOSED = "Closed under the global context"


def private(path):
    require(path.resolve(strict=True) == path and path.is_dir() and path.stat().st_uid == os.getuid()
            and path.stat().st_mode & 0o777 == 0o700, f"expected private directory {path}")


def preflight(cache, lean):
    require(cache.is_absolute() and lean.is_absolute(), "absolute cache and Lean paths required")
    inputs = k04_verify.preflight(lean, cache / driver.ZIG)
    private(ROOT / ".evidence")
    check_inputs(inputs)
    return inputs


def check_inputs(inputs):
    require(REQUIRED <= inputs.keys(), f"missing K0.5 inputs: {REQUIRED - inputs.keys()}")
    for name, pin in {**PINS, "docs/k05-spec.md": FROZEN}.items():
        require(inputs[name][0] == pin, "changed pinned input: " + name)


def record(run, kind, argv, inputs, status):
    private(run)
    for filename in ("packet.md", "trial.json", "output.log"):
        file = run / filename
        regular(file)
        require(file.stat().st_mode & 0o777 == 0o600, f"private evidence required: {filename}")
    path = run / "trial.json"
    data = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    trial_result(path, data, "K0.5")
    require(data["kind"] == kind and data["argv"] == argv and data["python"] == sys.version
            and data["exit_code"] == status == int(kind == "mutation"), "trial identity or exit")
    require(candidate(data["inputs"]) == candidate(inputs), "changed trial inputs")
    require((run / "packet.md").read_bytes() == packet(plan(ROOT), "K0.5").encode(), "wrong packet")
    require(0 < data["finished"] - data["started"] < 1800, "trial time limit")
    return data


def stages(log, cache, lean, root, mutate):
    """Parse k03.Trial records, checking the full command, boundaries, status and data."""
    raw, metadata, end = {}, [], 0
    for match in re.finditer(rb"^(\w+) exit=(-?\d+) seconds=(\d+\.\d{6}) log_bytes=(\d+) sha256=([a-f0-9]{64})$", log, re.M):
        name = match[1].decode()
        status, seconds, size = int(match[2]), float(match[3]), int(match[4])
        start = match.start() - size
        require(name in driver.STAGES and name not in raw and start >= end, "unexpected stage or size")
        folder, argv = driver.command(name, cache, lean, root)
        command = f"cwd={folder} " + " ".join(map(str, argv))
        headers = log[end:start].decode().splitlines()
        require(headers and headers[-1] == command and not any(h.startswith("cwd=") for h in headers[:-1]),
                f"{name}: missing or wrong command")
        output = log[start:match.start()]
        require(sha(output) == match[5].decode() and 0 < seconds < 1800, f"{name}: stage digest or timing")
        require(status == int(mutate and name in driver.CONTROLS), f"{name}: unexpected exit {status}")
        raw[name] = output.decode()
        metadata.append(dict(name=name, command=command, exit_code=status, seconds=seconds, size=size,
                             sha256=sha(output)))
        end = match.end()
    require(tuple(raw) == driver.STAGES and not re.search(rb"^cwd=", log[end:], re.M), "incomplete stage sequence")
    return raw, metadata


def identities(log, cache, sources, mutate):
    ids = {}
    for pin, name in re.findall(r"^([a-f0-9]{64}) (.+)$", log, re.M):
        require(name not in ids, "duplicate artifact: " + name)
        ids[name] = pin
    expected = {sys.executable: digest(Path(sys.executable))}
    for name in ("bin/rocq", "lib/coq", "lib/rocq-runtime"):
        key = pins.SWITCH / name
        expected[str(cache / key)] = (pins.FILES | pins.TREES)[key]
    for base in (pins.GENERATED, pins.CHECKED):
        files = ["config.json", "riscv_extras.v", "rv64d_types.v"]
        files.extend(["rv64d.v"] if base == pins.GENERATED else ["Config.v", "Config.vo"])
        for name in files:
            expected[str(cache / base / name)] = pins.FILES[base / name]
    for name in ("rv64d.v", "rv64d.glob", "riscv_extras.vo", "rv64d_types.vo", "rv64d.vo"):
        expected[str(driver.MODEL / name)] = pins.FILES[pins.CHECKED / name]
    for name in ("riscv_extras.vo", "rv64d_types.vo"):
        expected[str(driver.COMBINED / name)] = pins.FILES[pins.CHECKED / name]
    for name, source in sources.items():
        path = driver.folder(name) / (name + ".v")
        expected[str(path)] = sha(source.encode())
        if not (mutate and name in driver.CONTROLS):
            obj = str(path.with_suffix(".vo"))
            expected[obj] = k03.CONFIG_VO if name == "Config" else ids[obj]
    require(ids == expected, "wrong pinned or generated artifacts")
    require(ids["build/universal/Universal.v"] == UNIVERSAL[mutate]
            and ids["build/universal/UniversalCheck.v"] == UNIVERSAL_CHECK,
            "changed universal proof or assertion")
    return ids


def dependencies(arguments, mutate):
    """Expected direct dependency classes on the pinned model."""
    closed = """config_is_valid k03_config_valid read_le32_exact is_fetch_exact run_read run_write
        read_le32_bytes run_bind run_trace reply_exact run_forces forced_bound forced_unique run_maximal
        full_word time_shadow profile_extensions fixed_isa counter_access inactive_hpm accepted_cause
        loaded_exact protection_exact napot legal_start witness_start take_read take_write take_mret
        take_addi timer_due decoded_mret decoded_addi successor_target combine resume_prefix
        prefix_pair combine_pair sampled frames returned"""
    result = dict.fromkeys(closed.split(), set())
    for name in ("hpm_dispatch", "counter_aliases", "initial_profile", "boundaries"):
        result[name] = {"get_16_random_bits"}
    result["mret_redirect"] = {"cancel_reservation"}
    result["fetch_sites"] = {"plat_term_write"}
    result["active_first"] = result["active_second"] = set(arguments) - {"valid_reservation"}
    for name in ("try_step", "cut_first", "cut_second", "execute_first", "execute_second",
                 "two_steps", "witness_retired"):
        result[name] = set(arguments)
    if not mutate:
        result["user_mode_required"] = set(arguments)
    return result


def direct(raw, sources, arguments, mutate):
    required = dependencies(arguments, mutate)
    reports = {}
    for module in universal.MODULES:
        if module == "Check" and mutate:
            continue
        text = sources[module]
        names = universal.reports(text)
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


def exports(name, output, constants, arguments, count):
    require("Axioms:" not in output and output.splitlines().count(CLOSED) == count,
            f"{name}: incomplete closed reports")
    require(re.findall(r"^Expands to: Constant ([\w.]+)$", output, re.M)
            == [f"Riscv.{name}.{key}" for key in constants], f"{name}: missing exports")
    for key in constants:
        args = single(rf"^Arguments {key}\s+\(([\w\s]+)\)%_function_scope", output)
        require(args.split() == arguments, "unexpected exported arguments: " + key)


def semantics(raw, sources, model, mutate):
    externals = universal.inventory(model)
    arguments = [key for key in externals if key not in UNUSED]
    require(len(arguments) == 73, "unexpected K0.3 active external inventory")
    rows = driver.observations(raw["Entry"], mutate)
    require(driver.observations(raw["Universal"], mutate) == rows, "direct/universal observations")
    for name in ("Entry", "Universal"):
        for theorem in ("two_steps", "witness_retired"):
            require(k03.checked(raw[name], theorem), f"{name}: missing {theorem}")
    for name in driver.CONTROLS:
        if mutate:
            driver.rejection(name, sources[name], 1, raw[name])
        else:
            require(k03.checked(raw[name], "user_mode_required"), f"{name}: missing User check")
    reports = direct(raw, sources, arguments, mutate)
    count = len(reports) - int(not mutate) + len(externals)
    exports("Universal", raw["Universal"], universal.EXPORTS, arguments, count)
    if not mutate:
        exports("UniversalCheck", raw["UniversalCheck"], ["user_mode_required"], arguments, 1)
    return dict(observations=rows, direct_reports=reports, external_arguments=arguments,
                combined_closed=len(reports) + len(externals), inhabitants=len(externals))


def resources(log, supervision):
    wall, rss, disk, build = single(
        r"^trial seconds=([\d.]+) peak_rss_bytes=(\d+) sampled_storage_kib=(\d+) build_kib=(\d+)$", log)
    time_rss = int(single(r"^ +(\d+)  maximum resident set size$", log))
    require(0 < float(wall) < 1800 and 0 < supervision["outer_seconds"] < 1800
            and 0 < int(rss) < RSS_LIMIT and 0 < time_rss < RSS_LIMIT
            and 0 < int(build) <= int(disk) < DISK_LIMIT
            and 0 < supervision["aggregate_storage_kib"] < DISK_LIMIT
            and 0 < supervision["sampled_rss_bytes"] < RSS_LIMIT
            and supervision["storage_samples"] >= 2 and supervision["rss_samples"] > 0,
            "missing or over-budget resource report")
    return dict(driver_seconds=float(wall), driver_rss_bytes=int(rss), time_rss_bytes=time_rss,
                driver_storage_kib=int(disk), build_kib=int(build))


def audit(run, data, tmp, cache, lean, supervision):
    import k05_image
    log = (run / "output.log").read_bytes()
    text = log.decode()
    mutate = data["kind"] == "mutation"
    require("Traceback" not in text and text.count("Error:") == 2 * mutate, "unrelated errors")
    work = Path(single(r"^trial_root (.+)$", text))
    require(work.parent == tmp and work.name.startswith("kuzelan-trial-") and not work.exists(),
            "expected one fresh disposable copy")
    raw, metadata = stages(log, cache, lean, work, mutate)
    image = k05_image.audit_log(raw["image"], lean, cache / driver.ZIG)
    files = driver.sources(k05_image.linked_from_log(raw["image"]), mutate)
    model = (cache / pins.CHECKED / "rv64d.v").read_bytes()
    files.update(universal.generate(model, files))
    ids = identities(text, cache, files, mutate)
    require(ids["build/k05/Linked.v"] == image["Linked.v"], "compiled input differs from Lean extraction")
    return dict(run=run.name, child_status=data["exit_code"], workdir=str(work), argv=data["argv"],
                record_sha256=digest(run / "trial.json"), transcript_sha256=data["log_sha256"],
                packet_sha256=digest(run / "packet.md"), harness_seconds=data["finished"]-data["started"],
                stages=metadata, artifacts=image, identities=ids, supervision=supervision,
                **resources(text, supervision), **semantics(raw, files, model, mutate))


def save(path, value):
    with path.open("x") as out:
        json.dump(value, out, sort_keys=True, indent=2)
        out.write("\n")


def run_phase(cache, lean, archive, name, inputs, tmp, roots, deadline, report):
    require(snapshot(ROOT) == inputs, "candidate changed before trial")
    archive.mkdir(mode=0o700)
    wrapper = archive / "wrapper.log"
    argv = ["/usr/bin/time", "-l", "python3", "-I", "-B", "tools/k05.py", str(cache), str(lean)]
    if name == "mutation":
        argv.append("--mutate")
    cmd = ["./dev", "trial", "K0.5", name, "--", *argv]
    prefix = f"K0.5-{name}-"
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
    data = record(run, name, argv, inputs, status)
    report.update(audit(run, data, tmp, cache, lean, report["supervision"]))
    require(snapshot(ROOT) == inputs, "candidate changed during trial")
    print(f"{run.name} exit {status}, {report['combined_closed']} universal reports closed", flush=True)


def compare(trials):
    baseline = trials["proof"]
    require(len({t["workdir"] for t in trials.values()}) == len(trials), "reused trial copy")
    for name in ("mutation", "restore"):
        actual = trials[name]
        for key in ("candidate_sha256", "artifacts", "packet_sha256", "external_arguments"):
            require(actual[key] == baseline[key], "changed " + key)
        if name == "restore":
            for key in ("identities", "observations", "direct_reports", "combined_closed"):
                require(actual[key] == baseline[key], "restore changed " + key)
        else:
            for path, pin in baseline["identities"].items():
                if Path(path).stem not in ("Entry", "Universal") and path not in (
                    "build/k05/Check.vo", "build/universal/UniversalCheck.vo"
                ):
                    require(actual["identities"][path] == pin, "unexpected mutation: " + path)
            required = baseline["direct_reports"].copy()
            del required["user_mode_required"]
            require(actual["direct_reports"] == required, "mutation changed dependencies")
        for a, b in zip(actual["stages"], baseline["stages"], strict=True):
            if a["name"] == "image":  # timed commands, independently checked for each run
                continue
            if name == "restore" or a["name"] in ("Config", "Linked", "Effects", "Fixture"):
                require(a["sha256"] == b["sha256"], "changed transcript: " + a["name"])


def auxiliary(archive, name, argv, tmp, summary):
    path = archive / (name + ".log")
    start = time.monotonic()
    with path.open("xb") as output:
        status = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT,
                                timeout=1800, env=dict(os.environ, TMPDIR=str(tmp))).returncode
    summary["checks"][name] = dict(argv=argv, exit_code=status, seconds=time.monotonic()-start,
                                   sha256=digest(path))
    require(status == 0, f"failed {name}, inspect {path}")
    return path.read_text()


def sequence(cache, lean, run, names, summary):
    inputs = preflight(cache, lean)
    private(run)
    require(run.parent == ROOT / ".evidence" and not (set(names) - set(PHASES)), "invalid replay request")
    summary.update(inputs=inputs, candidate_sha256=candidate(inputs), frozen_requirement_sha256=FROZEN,
                   base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   cache=str(cache), lean=str(lean), checks={}, trials={}, concurrent_build_jobs=1)
    print(f"candidate {summary['candidate_sha256']} ({len(inputs)} files)", flush=True)
    with tempfile.TemporaryDirectory(prefix="k05-verify-") as tmp_name:
        tmp = Path(tmp_name).resolve()
        require(ROOT not in tmp.parents, "select a TMPDIR outside the checkout")
        roots = storage_roots([cache.parent, lean.parent.parent, run.parent, tmp])
        summary["storage_roots"] = list(map(str, roots))
        disk_usage(roots)
        pin_argv = [sys.executable, "-I", "-B", "tools/k03_pins.py", str(cache)]
        label = "pins" if names == PHASES else names[0] + "-pins"
        pin_log = auxiliary(run, label, pin_argv, tmp, summary)
        require(pin_log == "K0.3 cache verified: 41 pins, SHA-256 "
                "5a5d58f9ab0cbe148ee8b770747c26470f98d03db288199ddfddf97a952281ca\n",
                "unexpected installed pin inventory")
        deadline = float("inf")
        for name in names:
            summary["trials"][name] = result = {}
            if name == "mutation":
                change = time.monotonic()
                deadline = change + 3600
            run_phase(cache, lean, run / name, name, inputs, tmp, roots, deadline, result)
            if name == "restore" and names == PHASES:
                elapsed = time.monotonic() - change
                require(elapsed < 3600, "mutation through restore wall limit")
                summary["change_through_restore_seconds"] = elapsed
            save(run / (name + ".json"), result)
        if names == PHASES:
            compare(summary["trials"])
            harness = auxiliary(run, "check", ["./dev", "check"], tmp, summary)
            require(all(f"test_k05_{module}." in harness for module in ("verify", "image"))
                    and harness.endswith("\nOK\n"), "missing regression tests")
            impact = auxiliary(run, "impact", ["./dev", "impact", "K0.5"], tmp, summary)
            require(impact.startswith("K0.5, ") and "K7.11" in impact, "incomplete roadmap impact")
            metrics = auxiliary(run, "metrics", ["./dev", "metrics", "K0.5"], tmp, summary)
            for name in PHASES:
                outcome = "nonzero" if name == "mutation" else "zero"
                count = single(rf"^{name} {outcome} count=(\d+) total_seconds=[\d.]+$", metrics)
                require(int(count) > 0, "missing local metrics " + name)
        require(snapshot(ROOT) == inputs, "candidate changed during verification")
        summary["final_storage_kib"] = disk_usage(roots)
        summary["verifier_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        require(0 < summary["verifier_rss_bytes"] < RSS_LIMIT, "verifier RSS")


def phase(cache: Path, lean: Path, run: Path, name: str):
    """Audit one fresh trial. No inter-trial comparison or claim of a full replay."""
    require(name in PHASES, "unknown trial")
    previous = os.umask(0o077)
    try:
        summary = {}
        sequence(cache, lean, run, (name,), summary)
        return summary["trials"][name]
    finally:
        os.umask(previous)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    preflight(args.cache, args.lean)
    archive = Path(tempfile.mkdtemp(prefix="verify-k05-", dir=ROOT / ".evidence"))
    print(f"evidence {archive}", flush=True)
    summary = dict(schema="k05-verification-v1", status="incomplete",
                   obligations=dict(witness="proof", proof="proof", mutation="mutation",
                                    restore="restore", replay="restore"))
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, k03.interrupted)
    try:
        sequence(args.cache, args.lean, archive, PHASES, summary)
        summary["status"] = "matched"
    except (Exception, KeyboardInterrupt) as exc:
        summary.update(status="failed", error=f"{type(exc).__name__}: {exc}")
        raise
    finally:
        save(archive / "summary.json", summary)
    print("Proof with witness, Machine control and restored replay matched.")
    print(archive / "summary.json", digest(archive / "summary.json"))


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.5 verification failed: {exc}")
