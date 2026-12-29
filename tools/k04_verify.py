"""From the checkout root: python3 -I -B tools/k04_verify.py LEAN ZIG."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dev import ROOT, digest, packet, plan, require, run_command, snapshot
from dev_handoff import candidate, regular, trial_result, unique_object

KINDS = ("witness", "proof", "mutation", "restore", "replay")
PREAMBLE = (
    b"**Accepted by the maintainer on 26 December 2026** for host-side extraction under load profile v1. "
    b"See the [maintainer decision](#maintainer-decision).\n\n"
    b"**Historical specification.** The opening status below predates implementation.\n\n"
)
FROZEN = "23abcd1cbdcd7339bc01518e6d01c35d6ecfbefaad6a3fb55627b7599ecdb4e7"
PINS = {
    "tools/host.py": "1a2bd972643abbad0e6e75ee34e5e6621086ae82ecc9abf05b04a5c18cdbe6e3",
    "tools/k04.py": "70d9c4c391760cbd9260adabfb30f1a91c5d28803538937715aee0ebe76dc281",
    "proof/k04/Image.lean": "fec2a94bc16b8bafb978004411c923f318a9a151303a4ad25c96eb0953cb07f4",
    "proof/k04/Main.lean": "fcaffe8436a85b01a49f25e621cf5d15a5a532d9f70f0df3c02c859a9044e8c7",
    "proof/k04/Fixtures.lean": "cb0ba9f0132e6a6c13b273b556ccd7032580e196c1e82fc7872a85e7e4b47a54",
    "proof/k03/first.s": "db17b7de30fcc3f39e8a7ba81248e43f06e76b47f195cda37f23a63eeaabb02b",
    "proof/k03/first.ld": "7d4e1d238eb30769a7e8c016358fb7352f429e9995ee0af5e44653f99a6f7674",
}
LINKED = {
    "first.o": (440, "8252bc02dc61e78d710e83e6d17c3d3976d467c6b4a72d4732cecb14119ee98f"),
    "first.elf": (4312, "4035bc3e702b033c9c35d918313252a72d81591c3abe839d55ece11474d72126"),
    "multi.o": (624, "fe3fa1a1224ac2b7e47643d48d0e9e4e3dd364a76ca621f162577b60f48dc636"),
    "multi.elf": (8544, "a8d770792625d2ebce251ed729570a023f60c52223e94172b087ab84fc1baac3"),
}
GENERAL = """field_step readLE_exact parse_exact header_exact flags_exact record_exact table_exact
extract_some_iff accept_exact reject_exact header_truncated table_truncated source_bound offset_rejected
unique_index overlap_rejected found_cover find_cover cell_exact lookup_exact lookup_present lookup_absent
image_exact field_congr declaration_congr transfer extract_congr lookup_congr""".split()
FIXTURES = """first_exact multi_exact adjacent_exact short_exact fill_overlap duplicate_load far_offset
data_entry partial_entry writable_code wrap_end short_header short_table table_end_exact table_one_short
subject_exact""".split()
B, D, T = 0x80000000, 0x80002000, 0x80003000


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_requirement(record):
    require(record.startswith(PREAMBLE), "changed K0.4 preamble")
    start = len(PREAMBLE)
    require(sha(record[start:start+8984]) == FROZEN, "changed requirement")


def preflight(lean, zig):
    require(Path.cwd() == ROOT, "run from checkout root")
    require((platform.system(), platform.machine(), sys.version_info[:3]) ==
            ("Darwin", "arm64", (3, 15, 2)), "expected ARM64 macOS and Python 3.15.2")
    require(Path(sys.executable).samefile(shutil.which("python3")), "wrong python3 on PATH")
    for tool, pin in [
        (sys.executable, "6cc907e4a022fefc843bcd93954eaf5a2cbfc77a095640bfadeeed96154190c5"),
        (lean, "9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437"),
        (zig, "b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593"),
    ]:
        require(Path(tool).is_absolute() and digest(Path(tool)) == pin, f"wrong executable {tool}")
    inputs = snapshot(ROOT)
    for name, pin in PINS.items():
        require(inputs[name][0] == pin, f"source changed: {name}")
    require({"tools/k04_verify.py", "tools/test_k04_verify.py", "proof/k04/multi.ld",
             "proof/k04/multi.s", "evidence/K0.4.md"} <= inputs.keys(), "incomplete K0.4 inputs")
    check_requirement(Path("evidence/K0.4.md").read_bytes())
    evidence = ROOT / ".evidence"
    require(not evidence.is_symlink() and not subprocess.call(["git", "check-ignore", "-q", ".evidence/"])
            and not subprocess.check_output(["git", "ls-files", "--", ".evidence"]), "unsafe evidence path")
    evidence.mkdir(mode=0o700, exist_ok=True)
    return inputs


# Independent of the extractor, Lean fixture definitions and encoded file headers.
def image(addresses, data=None, size=16, adjacent=False, header=False):
    offset, code = (0, [127, 69, 76, 70]) if header else (4096, [147, 2, 160, 2])
    segments = [[5, offset, B, 4, 8192 if adjacent else 4, 4096]]
    cells = {B+i: [v, 5, offset+i] for i, v in enumerate(code)}
    if adjacent:
        cells[B+4] = cells[D-1] = [0, 5, None]
    if data is not None:
        segments.append([6, 8192, data, 4, size, 4096])
        for i, v in enumerate([17, 0, 165, 255]):
            cells[data+i] = [v, 6, 8192+i]
        for i in range(4, size):
            cells[data+i] = [0, 6, None]
    return [B, segments, [[a, *cells.get(a, [])] for a in addresses]]


def expectations(move):
    a = [*range(B, B+5), *range(D-1, D+17), *range(T-1, T+17)]
    return dict(first=image(a), multi=image(a, D), subject=image(a, T if move else D),
                adjacent=image(a, D, adjacent=True), short=image(a, D, 15), overlap=None)


def check_binding(binding, disk, move):
    lines = binding.split("\n")
    require(lines[3:] == [f"def shifted : Bool := {str(move).lower()}", ""], "wrong binding shape")
    for line, (name, data) in zip(lines[:3], disk.items(), strict=True):
        match = re.fullmatch(rf"def {name} : File := unpack {len(data)} \[(.+)\]", line)
        require(match, f"invalid definition of {name}")
        words = match[1].split(", ")
        require(len(words) == (len(data)+127)//128, f"wrong word count for {name}")
        for pos, word in enumerate(words):
            chunk = data[pos*128:pos*128+128]
            require(re.fullmatch("0x[0-9a-f]+", word) and int(word, 16).bit_length() <= 8*len(chunk)
                    and int(word, 16).to_bytes(len(chunk), "little") == chunk, f"{name} word {pos}")


def checked_source(binding, move):
    src = ROOT / "proof/k04"
    body = b"\n".join((src / f"{name}.lean").read_bytes() for name in ("Image", "Main", "Fixtures"))
    body = body.replace(b"-- INPUTS\n", binding.encode())
    if not move:
        body += b"\n#print axioms K04.Fixtures.original_layout\n"
    return body


def proof_output(disk, probes, move):
    for name in GENERAL:
        if name in ("lookup_congr", "source_bound"):
            yield f"'K04.{name}' does not depend on any axioms"
        else:
            yield f"'K04.{name}' depends on axioms: [propext, Quot.sound]"
    for name in FIXTURES:
        yield f"'K04.Fixtures.{name}' depends on axioms: [propext]"
    for name, data in disk.items():
        yield f"transcription {name} {data.hex()}"
    for name, value in probes.items():
        yield f"probe {name} " + json.dumps(value, separators=(",", ":"))
    if move:
        yield "Checked.lean:628:80: error: Tactic `decide` proved that the proposition"
        yield "  atAddress subject D = some { value := 17, flags := 6, source := some 8192 }"
        yield "is false"
    else:
        yield "'K04.Fixtures.original_layout' depends on axioms: [propext]"


def audit_log(log, lean, zig, move):
    lines = iter(log.split("\n"))
    timings = {}
    artifacts = LINKED.copy()

    def take(prefix):
        line = next(lines, None)
        require(line is not None and line.startswith(prefix), f"expected {prefix[:90]}")
        return line[len(prefix):]

    def expect(line):
        require(not take(line), f"unexpected suffix after {line[:90]}")

    def stage(name, status=0):
        seconds = take(f"stage {name} {status} ")
        require(re.fullmatch(r"\d+\.\d{6}", seconds) and 0 < float(seconds) <= 120, f"time for {name}")
        timings[name] = float(seconds)

    def artifact(name):
        length, pin = artifacts[name]
        expect(f"artifact {name} {length} {pin}")

    for name, step in (("first", "k03"), ("multi", "k04")):
        expect(f"command {name}-assemble {zig} -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
               f"-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o {name}.o {name}.s")
        stage(name+"-assemble")
        artifact(name+".o")
        expect(f"command {name}-link {zig} ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
               f"--fatal-warnings --strip-all -T ../../proof/{step}/{name}.ld -o {name}.elf {name}.o")
        stage(name+"-link")
        artifact(name+".elf")
    subject = take("artifact subject.elf ")
    expect("changes [137, 145]" if move else "changes []")
    disk = {}
    for name in ("first", "multi", "subject"):
        value = take(f"disk {name} ")
        data = bytes.fromhex(value)
        require(value == data.hex(), "invalid disk encoding")
        disk[name] = data
        if name != "subject":
            require((len(data), sha(data)) == LINKED[name+".elf"], f"{name} bytes")
    original = disk["multi"]
    target = (T if move else D).to_bytes(8, "little")
    require(original[136:152] == D.to_bytes(8, "little")*2 and
            disk["subject"] == original[:136] + target*2 + original[152:], "wrong address change")
    data = disk["subject"]
    artifacts["subject.elf"] = (len(data), sha(data))
    require(subject == f"{len(data)} {sha(data)}", "subject digest")
    binding = json.loads(take("binding "))
    check_binding(binding, disk, move)
    source = checked_source(binding, move)
    artifacts["Checked.lean"] = (len(source), sha(source))
    artifact("Checked.lean")
    expect(f"command check {lean} -j1 -t0 -DwarningAsError=true Checked.lean")
    probes = expectations(move)
    for line in proof_output(disk, probes, move):
        expect(line)
    stage("check", int(move))
    if move:
        expect("rejected K04.Fixtures.original_layout")
    metrics = json.loads(take("metrics "), object_pairs_hook=unique_object)
    require(list(lines) == [""], "unexpected output or incomplete log")
    require(set(metrics) == {"seconds", "output_bytes", "self_maxrss", "children_maxrss"}, "wrong metrics")
    require(type(metrics["seconds"]) is float and sum(timings.values()) <= metrics["seconds"] <= 120,
            "driver time outside limits")
    for name, limit in (("self_maxrss", 2**32), ("children_maxrss", 2**32), ("output_bytes", 2**30)):
        require(type(metrics[name]) is int and 0 < metrics[name] <= limit, f"{name} outside limits")
    require(metrics["output_bytes"] >= sum(size for size, _ in artifacts.values()), "missing build outputs")
    return dict(artifacts=artifacts, probes=probes, metrics=metrics, stages=timings)


def audit_record(run, kind, argv, inputs):
    path = run / "trial.json"
    regular(path)
    record = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    trial_result(path, record, "K0.4")  # finished, valid fields, timestamps and matching log digest
    require(record["kind"] == kind and record["argv"] == argv and record["python"] == sys.version and
            record["exit_code"] == int(kind == "mutation"), "wrong trial identity or exit")
    require(candidate(record["inputs"]) == candidate(inputs), "input drift")
    require(0 < record["finished"] - record["started"] <= 120, "trial duration outside limits")
    return record


def run_trial(kind, lean, zig):
    """Run one fresh trial. Return (audited report, evidence directory, log text)."""
    return _trial(kind, lean, zig, preflight(lean, zig))


def _trial(kind, lean, zig, inputs, archive=None):
    require(kind in KINDS, "unexpected trial kind")
    require(snapshot(ROOT) == inputs, "candidate changed between trials")
    move = kind == "mutation"
    argv = ["python3", "-I", "-B", "tools/k04.py", str(lean), str(zig)] + (["--move"] if move else [])
    command = ["./dev", "trial", "K0.4", kind, "--", *argv]
    prefix = f"K0.4-{kind}-"
    prior = set((ROOT / ".evidence").glob(prefix+"*"))
    start = time.monotonic()
    with ((archive / f"{kind}.log").open("x+b") if archive else tempfile.TemporaryFile()) as wrapper:
        status = run_command(command, 120, stdin=subprocess.DEVNULL, stdout=wrapper, stderr=subprocess.STDOUT)
        wrapper.seek(0)
        output = wrapper.read().decode()
    elapsed = time.monotonic() - start
    require(status == int(move) and 0 < elapsed <= 120, f"{kind} exit {status}, {elapsed}s: {output}")
    found = re.fullmatch(r"Local trial only\. Inspect (.+)\nProcess exit " + str(status) +
                         r"\. Inspect the semantic outcome separately\.\n", output)
    require(found, f"unexpected wrapper output: {output}")
    run = Path(found[1])
    require(run.parent == ROOT / ".evidence" and run.name.startswith(prefix) and run not in prior,
            "wrong or stale trial directory")
    record = audit_record(run, kind, argv, inputs)
    require((run / "packet.md").read_bytes() == packet(plan(ROOT), "K0.4").encode(), "wrong packet")
    log = (run / "output.log").read_bytes().decode()
    report = audit_log(log, lean, zig, move)
    peaks = [resource.getrusage(who).ru_maxrss for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    require(all(0 < peak <= 2**32 for peak in peaks), "supervisor RSS outside limits")
    require(report["metrics"]["seconds"] <= elapsed, "driver exceeds supervised time")
    generated = report["metrics"]["output_bytes"] + len(output.encode()) + sum(
        (run / name).stat().st_size for name in ("packet.md", "trial.json", "output.log"))
    require(generated <= 2**30, "build and trial outputs over 1 GiB")
    require(snapshot(ROOT) == inputs, "candidate changed during trial")
    report.update(kind=kind, run=run.name, argv=argv, exit_code=status, seconds=elapsed, maxrss=peaks,
                  generated_bytes=generated,
                  inputs_sha256=candidate(inputs), trial_sha256=digest(run / "trial.json"),
                  log_sha256=record["log_sha256"])
    return report, run, log


def cli_cases(mutation_log, addresses):
    # audit_log already matched the complete disk lines against the pins and the exact move.
    disk = {}
    for line in mutation_log.split("\n"):
        if line.startswith("disk "):
            _, name, encoded = line.split()
            disk[name] = bytes.fromhex(encoded)
    first, multi = disk["first"], disk["multi"]
    table = first[:72] + bytes(8) + first[80:120]
    overlap = multi[:104] + (8193).to_bytes(8, "little") + multi[112:]
    yield "first", first, image(addresses)
    yield "multi", multi, image(addresses, D)
    yield "moved", disk["subject"], image(addresses, T)
    yield "table120", table, image(addresses, header=True)
    yield "table119", table[:-1], None
    yield "overlap", overlap, None
    yield "missing", None, None


def run_cli(lean, mutation_log, archive, summary):
    start = time.monotonic()
    directory = archive / "cli"
    directory.mkdir()
    cases = {}
    phase = summary["cli"] = dict(cases=cases)
    addresses = [D+1, *range(B, B+5), *range(T-1, T+17), *range(D-1, D+17), B]
    flags = [arg for a in addresses for arg in ("--address", hex(a))]
    # The pinned CLI also writes one transient Query.lean per regular file.
    source_bytes = 1 + sum((ROOT / "proof/k04" / f"{name}.lean").stat().st_size for name in ("Image", "Main"))
    transient = 0
    for name, data, expected in cli_cases(mutation_log, addresses):
        path = directory / (name + ".elf")
        argv = ["python3", "-I", "-B", "tools/k04.py", str(lean), "--extract", str(path), *flags]
        row = cases[name] = dict(argv=argv, exit_code=None, input_bytes=None, input_sha256=None)
        if data is None:
            require(not path.exists(), f"{path} must be missing")
            want = (2, b"", b"K0.4 error: expected a regular file and natural addresses\n")
        else:
            path.write_bytes(data)
            require(path.read_bytes() == data, f"CLI input mismatch: {name}")
            row.update(input_bytes=len(data), input_sha256=sha(data))
            transient += source_bytes
            want = (int(expected is None), (json.dumps(expected, separators=(",", ":")) + "\n").encode(), b"")
        out, err = directory / (name + ".stdout"), directory / (name + ".stderr")
        before = time.monotonic()
        try:
            with out.open("xb") as stdout, err.open("xb") as stderr:
                remaining = start + 120 - time.monotonic()
                require(remaining > 0, "CLI deadline expired")
                row["exit_code"] = run_command(argv, remaining, stdin=subprocess.DEVNULL,
                                               stdout=stdout, stderr=stderr)
        finally:
            peaks = [resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
            row.update(seconds=time.monotonic()-before, maxrss=peaks)
            generated = transient + sum(p.stat().st_size for p in directory.iterdir())
            phase.update(seconds=time.monotonic()-start, generated_bytes=generated)
        require(0 < row["seconds"] <= phase["seconds"] <= 120 and 0 < generated <= 2**30
                and all(0 < peak <= 2**32 for peak in peaks), f"CLI limits: {name}")
        row.update(stdout_sha256=digest(out), stderr_sha256=digest(err))
        require((row["exit_code"], out.read_bytes(), err.read_bytes()) == want, f"CLI mismatch: {name}")
    phase["seconds"] = time.monotonic() - start
    require(0 < phase["seconds"] <= 120, "CLI deadline expired")
    require(list(cases) == ["first", "multi", "moved", "table120", "table119", "overlap", "missing"],
            "incomplete CLI checks")


def verify(lean, zig, archive, summary, inputs):
    summary.update(inputs=inputs, candidate_sha256=candidate(inputs), frozen_requirement_sha256=FROZEN,
                   base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   python=sys.version, trials={}, checks={})
    print(f"candidate {candidate(inputs)}, {len(inputs)} files", flush=True)
    for kind in KINDS:
        if kind == "mutation":
            change = time.monotonic()
        report, run, log = _trial(kind, lean, zig, inputs, archive)
        summary["trials"][kind] = report
        if kind == "mutation":
            mutation_log = log
        if kind == "restore":
            duration = time.monotonic() - change
            summary["change_through_restore_seconds"] = duration
            require(0 < duration <= 240, "mutation through restore exceeded 240 seconds")
        # Compare every deterministic line, including complete files and Lean transcriptions.
        stable = [line for line in log.splitlines() if not line.startswith(("stage ", "metrics "))]
        if kind == "witness":
            clean = stable
        elif kind != "mutation":
            require(stable == clean, "clean replay differed from witness")
        print(f"{run.name} exit {report['exit_code']}, {report['seconds']:.3f}s", flush=True)

    run_cli(lean, mutation_log, archive, summary)
    for name in ("check", "impact", "metrics"):
        path = archive / f"{name}.log"
        command = ["./dev", name] + ([] if name == "check" else ["K0.4"])
        with path.open("xb") as log:
            status = run_command(command, 180, stdout=log, stderr=subprocess.STDOUT)
        summary["checks"][name] = dict(argv=command, exit_code=status, sha256=digest(path))
        require(status == 0, f"inspect {path}")
        if name == "check":
            require("test_k04_verify." in path.read_text(), "verifier regressions were not discovered")
    require(snapshot(ROOT) == inputs, "candidate changed during replay")


def interrupted(signum, frame):
    raise KeyboardInterrupt(f"signal {signum}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("zig", type=Path)
    args = parser.parse_args()
    signal.signal(signal.SIGHUP, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    inputs = preflight(args.lean, args.zig)
    archive = Path(tempfile.mkdtemp(prefix="verify-k04-", dir=ROOT / ".evidence"))
    print(f"evidence {archive}", flush=True)
    summary = dict(status="incomplete")
    try:
        verify(args.lean, args.zig, archive, summary, inputs)
        summary["status"] = "matched"
    except (Exception, KeyboardInterrupt) as exc:
        summary.update(status="failed", error=str(exc))
        raise
    finally:
        path = archive / "summary.json"
        path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
        print(f"{path} SHA-256 {digest(path)}")
    print("Five K0.4 trials and seven CLI cases matched. See evidence/K0.4.md for the maintainer decision.")


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        sys.exit(f"K0.4 verification failed: {exc}")
