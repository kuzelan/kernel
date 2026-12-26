"""Replay and audit K0.3 on the pinned Darwin host."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import struct
import subprocess
import sys
import tempfile
import time
import zlib

KINDS = ("witness", "proof", "mutation", "restore", "replay")
THREE_BUILD = ("proof", "mutation", "restore")
STAGES = "link Config Linked Effects Start Witness callbacks coverage Lifted Replay Step".split()
EXPORTS = "try_step maximal_step exact_sites guarded_exact_sites first_instruction_exact".split()
LIFTED = ("wX wX_bits tick_pc update_mip mem_read_priv_meta mem_read execute_ITYPE execute "
          "fetch_bytes fetch run_hart_active try_step").split()
GUARDED = ("wX wX_bits tick_pc update_mip match_icount_triggers match_memory_trigger_before "
           "find_highest_priority_pending_trigger mem_read_priv_meta mem_read translate_vs_stage "
           "translateAddr execute_ITYPE execute fetch_bytes fetch run_hart_active try_step").split()
UNUSED = set(("__TraceMemoryRead __TraceMemoryWrite plat_term_read read_mem_ read_mem_exclusive_ "
              "read_mem_ifetch_ vtr_mnemonic_backwards vtr_mnemonic_backwards_matches "
              "write_mem_ write_mem_exclusive_").split())
MARK = "K03 first_instruction_exact x5 result"
RSS_LIMIT = 8 * 1024**3
DISK_LIMIT = 20 * 1024**2  # KiB from Darwin du -sk
UNIVERSAL_CLEAN = "d8739d4de4fee201345e9267009bab5f8f507a0dc91545055dd27988b36c7a55"
UNIVERSAL_MUTANT = "e474e7614c2fed42ff1c3a0fb5cf7497a5d5b7876a7f5a76e9cae17d7940be24"
FROZEN = "24f54a55454861c82bd5d2378da621caf61464806ab10d587bcafe0cc06c713f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest():
    names = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"])
    result = {}
    for name in map(os.fsdecode, names.rstrip(b"\0").split(b"\0")):
        path = Path(name)
        require(path.absolute() == path.resolve() and path.is_file(), f"unexpected input {name}")
        result[name] = [sha(path.read_bytes()), path.stat().st_mode & 0o777]
    return result


def plan(three_build):
    kinds = THREE_BUILD if three_build else KINDS
    obligations = {kind: kind for kind in KINDS}
    if three_build:
        # The direct stages precede Universal in both fresh clean runs.
        obligations.update(witness="proof", replay="restore")
    return dict(schema="k03-verification-v2" if three_build else "k03-verification-v1",
                status="incomplete", plan="three-build" if three_build else "five-build",
                trial_kinds=kinds, obligations=obligations)


def command(kind, cache):
    flags = ["--mutate"] if kind == "mutation" else []
    if kind in THREE_BUILD:
        flags.append("--universal")
    return ["./dev", "trial", "K0.3", kind, "--", "/usr/bin/time", "-l",
            "python3", "-I", "-B", "tools/k03.py", str(cache), *flags]


def single(pattern, text):
    found = re.findall(pattern, text, re.M)
    require(len(found) == 1, f"expected exactly one match for {pattern!r}, got {len(found)}")
    return found[0]


def unpack_stages(log, kind):
    outputs, stages = {}, []
    expected = STAGES + (["externs", "Universal"] if kind in THREE_BUILD else [])
    pattern = rb"(\w+) exit=(-?\d+) seconds=([\d.]+) log_bytes=(\d+) sha256=([a-f0-9]{64})"
    end = 0
    for row in re.finditer(rb"^\w+ exit=.*$", log, re.M):
        match = re.fullmatch(pattern, row[0])
        require(match, f"{kind}: incomplete stage record")
        name = match[1].decode()
        code, length = int(match[2]), int(match[4])
        start = row.start() - length
        boundary = log[end:start].splitlines()
        require(start >= end and boundary and boundary[-1].startswith(b"cwd=")
                and not any(line.startswith(b"cwd=") for line in boundary[:-1]),
                f"{kind}/{name}: output length crosses command boundary")
        data = log[start:row.start()]
        digest = sha(data)
        require(name not in outputs and digest == match[5].decode(), f"{kind}/{name}: stage digest")
        require(code == int(kind == "mutation" and name in ("Step", "Universal")), f"{kind}/{name}: status {code}")
        outputs[name] = data.decode()
        command_line = boundary[-1].decode()
        stages.append(dict(name=name, command_line=command_line, exit_code=code, seconds=float(match[3]),
                           size=length, sha256=digest))
        end = row.end()
    require(list(outputs) == expected, f"{kind}: stage order {list(outputs)}")
    require(not re.search(rb"^cwd=", log[end:], re.M), f"{kind}: unfinished stage")
    return outputs, stages


def artifact(log, link_log, ids, mutant):
    source = Path("proof/k03/first.s").read_bytes()
    instruction = b"addi x5, x0, 42"
    require(source.count(instruction) == 1, "expected exactly one ADDI source instruction")
    if mutant:
        source = source.replace(instruction, b"addi x6, x0, 42")
    require(single(r"^assembly=(.*)$", link_log) == f"{source!r} sha256={sha(source)}", "assembly mismatch")

    images = {}
    for name in ("first.o", "first.elf"):
        blob = single("^" + re.escape(name) + r" zlib\+base64 (.+)$", log)
        images[name] = zlib.decompress(base64.b64decode(blob, validate=True))
        require(sha(images[name]) == ids["build/k03/" + name], f"{name}: binary digest")

    elf = images["first.elf"]
    ident = b"\x7fELF\x02\x01\x01" + bytes(9)
    base = 0x80000000
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", elf)
    require(hdr == (ident, 2, 243, 1, base, 64, 4120, 0, 64, 56, 1, 64, 3, 2), "ELF header")
    segment = struct.unpack_from("<II6Q", elf, hdr[5])
    require(segment == (1, 5, 4096, base, base, 4, 4, 4096), "ELF RX PT_LOAD")
    word = elf[segment[2]:segment[2] + segment[5]]
    sections = list(struct.iter_unpack("<II4QII2Q", elf[hdr[6]:]))
    require(sections == [(0,) * 10, (1, 1, 6, base, 4096, 4, 0, 0, 4, 0),
                         (7, 3, 0, 0, 4100, 17, 0, 0, 1, 0)], "unexpected ELF sections")
    require(not any(elf[120:4096]) and elf[4100:4120] == b"\0.text\0.shstrtab\0" + bytes(3), "ELF padding")
    require(single(r"^ELF and program headers=(.+)$", link_log) == elf[:120].hex(" "), "ELF header dump")
    expected = (42 << 20) | ((6 if mutant else 5) << 7) | 0x13
    require(word == expected.to_bytes(4, "little"), "incorrect rd or immediate in loaded word")
    require(single(r"^word.bin (.+)$", link_log) == f"sha256={sha(word)} bytes={word.hex(' ')} decimal={list(word)}",
            "word.bin differs from segment")

    obj = images["first.o"]
    oh = struct.unpack_from("<16sHHIQQQIHHHHHH", obj)
    require(oh[:4] == (ident, 1, 243, 1) and oh[11] == 64 and oh[6] + 64 * oh[12] == len(obj),
            "relocatable object header")
    sections = list(struct.iter_unpack("<II4QII2Q", obj[oh[6]:]))
    require([s[4:6] for s in sections if s[1:3] == (1, 6)] == [(64, 4)]
            and not any(s[1] in (4, 9) for s in sections) and obj[64:68] == word, "object text or relocations")
    linked = single(r"^(From Stdlib Require Import ZArith\.[^\n]*\n(?:Definition linked[^\n]+\n){4})(?=cwd=)", log)
    require(sha(linked.encode()) == ids["build/k03/Linked.v"], "Linked.v digest")
    require(linked.splitlines()[1:] == [f"Definition linked{i} : bv 8 := Z_to_bv 8 0x{b:02x}."
                                       for i, b in enumerate(word)], "Linked.v differs from segment")
    return word, images


def direct_reports(raw, mutant, externals):
    def names(module):
        source = Path(f"proof/k03/{module}.v").read_text()
        return re.findall(r"^Print Assumptions (\w+)\.$", source, re.M)

    step = names("Step")
    require(step[-1] == "first_instruction_exact", "fixed x5 report missing")
    order = {m: names(m) for m in ("Config", "Effects", "Start", "Witness")}
    order.update(Linked=[], Lifted=["erase_" + n for n in LIFTED],
                 Replay=["erase_guarded_" + n for n in GUARDED] + step[:-1] + names("Callbacks") + names("Coverage"),
                 Step=[] if mutant else step)
    used = set(externals) - UNUSED
    require(len(externals) == len(set(externals)) == 83 and len(used) == 73, "model externals")
    # The source-ordered headings are unnamed in Rocq's output. Match the exact
    # dependency class for each reported name to the reviewed K0.3 table.
    requirements = {}
    def assign(group, dependencies):
        requirements.update(dict.fromkeys(group.split(), dependencies))
    assign("hpm_dispatch counter_aliases legal_start witness_profile", {"get_16_random_bits"})
    assign("translated fetched erase_fetch_bytes erase_fetch erase_guarded_translate_vs_stage "
           "erase_guarded_translateAddr erase_guarded_fetch_bytes erase_guarded_fetch", {"plat_term_write"})
    assign("active sites_exact active_with_trigger fetch_trigger_exact erase_execute erase_run_hart_active "
           "active_logged erase_guarded_execute erase_guarded_run_hart_active guarded_active", used - {"valid_reservation"})
    assign("try_step step_execution observed witness_retired first_instruction_exact maximal_step erase_try_step "
           "full_logged correspondence exact_sites erase_guarded_try_step guarded_full guarded_exact_sites", used)
    reports, closed, count = {}, 0, 0
    for module, names_in_order in order.items():
        blocks = re.split(r"^(Axioms:|Closed under the global context)\n", raw[module], flags=re.M)
        require(len(blocks) == len(names_in_order) * 2 + 1, f"{module}: missing or extra assumption report")
        for name, heading, body in zip(names_in_order, blocks[1::2], blocks[2::2], strict=True):
            params = re.findall(r"^([\w'.]+) :([^\n]*(?:\n  \S[^\n]*)*)", body, re.M)
            required = requirements.get(name, set())
            require((heading == "Axioms:") == bool(required) and len(params) == len(required)
                    and {k for k, _ in params} == required, f"{module}/{name}: assumptions differ")
            require(reports.setdefault(name, params) == params, f"{module}/{name}: repeated signature differs")
            closed += not required
            count += 1
    require((count, closed, len(reports)) == ((107, 73, 107) if mutant else (140, 95, 108)),
            "direct report counts")
    return count, closed


def observations(raw, word, mutant, externals):
    pair = "5, 42" if mutant else "42, 6"
    predictions = [f"Some (false, {pair}, 2147483652, 0)"] * 2
    predictions += [f"Some (4, 2147483648, {int.from_bytes(word, 'little')}, 4)"]
    for module in ("Replay", "Step", "Universal"):
        if module not in raw:
            continue
        report = raw[module]
        evaluations = list(re.finditer(r"^     = (.+)\n     : ", report, re.M))
        require([m[1] for m in evaluations] == predictions, module + ": witness/trigger")
        before, marker, after = report.partition(MARK)
        require(evaluations[-1].end() <= len(before), module + ": trigger after marker")
        if module != "Step":
            single(r"^guarded_exact_sites[ \t]*\n[ \t]+:", before)
        if module != "Replay":
            require(marker and MARK not in after and before.endswith("\n") and after.startswith("\n"),
                    module + ": fixed x5 marker")
            if mutant:
                line = 686 if module == "Step" else 122536
                prefix = rf'{MARK}\nFile "(?:\./)?{module}\.v", line {line}, characters 4-15:\nError:'
                context = "" if module == "Step" else r"\nIn environment\n(?:[^\n]*\n)+"
                diagnostic = re.escape('Unable to unify "42" with "5".')
                require(re.search(prefix + context + r"[ \t]*" + diagnostic + r"\s*\Z", report)
                        and report.count('Unable to unify "42" with "5".') == 1, module + ": wrong rejection")
    universal = raw.get("Universal", "")
    closed = universal.splitlines().count("Closed under the global context")
    args = []
    if universal and not mutant:
        require(closed == 191 and universal.endswith("Closed under the global context\n" * 191)
                and "Axioms:" not in universal, "combined assumption reports")
        require(re.findall(r"^Expands to: Constant Riscv\.Universal\.(\w+)$", universal, re.M) == EXPORTS,
                "missing or unexpected combined export")
        args = [name for name in externals if name not in UNUSED]
        for name in EXPORTS:
            arguments = single(rf"^Arguments {name}\s+\(([\w\s]+)\)%_function_scope", universal)
            require(arguments.split() == args, "combined parameter order for " + name)
    else:
        require(not closed and "Expands to: Constant Riscv.Universal." not in universal and "Axioms:" not in universal,
                "unexpected combined reports")
    return dict(tuples=predictions, combined_closed=closed, exports=EXPORTS if args else [], export_arguments=args)


def audit(run, kind, cache, inputs, packet, status, externals):
    require(run.stat().st_mode & 0o777 == 0o700 and not run.is_symlink(), "trial directory permissions")
    for file in ("output.log", "trial.json", "packet.md"):
        path = run / file
        require(path.is_file() and not path.is_symlink() and path.stat().st_mode & 0o777 == 0o600,
                f"{run.name}/{file}: expected private regular file")
    record_bytes = (run / "trial.json").read_bytes()
    r = json.loads(record_bytes)
    mutant = kind == "mutation"
    require((r["step"], r["kind"], r["state"], r["exit_code"], status) ==
            ("K0.3", kind, "finished", int(mutant), int(mutant)), f"{run.name}: wrapper/child status or state")
    require(r["argv"] == command(kind, cache)[5:] and r["inputs"] == inputs, "command or candidate mismatch")
    require(sha((run / "packet.md").read_bytes()) == packet, "trial packet")
    log = (run / "output.log").read_bytes()
    log_sha = sha(log)
    require(log_sha == r["log_sha256"], "trial log digest")
    raw, stages = unpack_stages(log, kind)
    text = log.decode()
    require("Traceback" not in text and text.count("Error:") == 2 * mutant, "unexpected diagnostics")
    ids = {}
    for pin, path in re.findall(r"^([a-f0-9]{64}) (.+)$", text, re.M):
        require(ids.setdefault(path, pin) == pin, "inconsistent identity for " + path)
        if path in inputs:
            require(pin == inputs[path][0], "candidate source hash " + path)
    for mod in ("Config", "Effects", "Start", "Witness", "Step"):
        subdir = "model" if mod == "Config" else "k03"
        require(ids[f"build/{subdir}/{mod}.v"] == inputs[f"proof/k03/{mod}.v"][0], mod + ": source binding")
    for mod in ("Config", "Linked", "Effects", "Start", "Witness", "Lifted", "Replay", "Step", "Universal"):
        subdir = {"Config": "model", "Universal": "universal"}.get(mod, "k03")
        compiled = mod in raw and not (mutant and mod in ("Step", "Universal"))
        require((f"build/{subdir}/{mod}.vo" in ids) == compiled, mod + ": unexpected object presence")
    require(("Universal.v" in ids) == ("Universal" in raw), "combined source identity")
    if "Universal" in raw:
        require(ids["Universal.v"] == (UNIVERSAL_MUTANT if mutant else UNIVERSAL_CLEAN),
                "unexpected combined source digest")
    word, images = artifact(text, raw["link"], ids, mutant)
    direct, closed = direct_reports(raw, mutant, externals)
    semantic = observations(raw, word, mutant, externals)
    wall, rss, disk, build = single(r"^trial seconds=([\d.]+) peak_rss_bytes=(\d+) sampled_storage_kib=(\d+) build_kib=(\d+)$", text)
    time_rss = int(single(r"^ +(\d+)  maximum resident set size$", text))
    harness_wall = r["finished"] - r["started"]
    require(0 < float(wall) < 1800 and 0 < harness_wall < 1800 and 0 < time_rss < RSS_LIMIT
            and 0 < int(rss) < RSS_LIMIT and 0 < int(build) <= int(disk) < DISK_LIMIT, "trial resource reports")
    copies = set(re.findall(r" -R (/.*?/kuzelan-trial-[^/ \n]+)/build/model Riscv ", text))
    require(len(copies) == 1, "expected one disposable build root")
    return (dict(run=run.name, argv=r["argv"], wrapper_status=status, child_status=r["exit_code"],
                 record_sha256=sha(record_bytes), transcript_sha256=log_sha, packet_sha256=packet,
                 workdir=copies.pop(), harness_seconds=harness_wall, driver_seconds=float(wall),
                 driver_rss_bytes=int(rss), time_rss_bytes=time_rss, driver_storage_kib=int(disk), build_kib=int(build),
                 stages=stages, artifacts=ids, word=word.hex(), direct_reports=direct, direct_closed=closed, **semantic),
            images)


def compare_trial(kind, result, images, trials, witness_images):
    if not trials:
        require(kind in ("witness", "proof"), "expected a clean baseline")
        return
    require(all(v["workdir"] != result["workdir"] for v in trials.values()), "reused disposable checkout")
    witness = trials["witness"] if "witness" in trials else trials["proof"]
    if kind == "mutation":
        for name, artifact_bytes in images.items():
            ref = witness_images[name]
            delta = [i for i, pair in enumerate(zip(ref, artifact_bytes, strict=True)) if pair[0] != pair[1]]
            require(delta == ([64, 65] if name == "first.o" else [4096, 4097]), name + ": changes outside rd")
        for path in ("build/k03/Step.v", "build/k03/Lifted.v", "build/k03/Guard.v", "build/k03/Replay.v"):
            require(result["artifacts"][path] == witness["artifacts"][path], "changed proof " + path)
        return
    baseline = trials["proof"] if kind == "restore" else witness
    require(images == witness_images, "changed clean binaries")
    actual = result["artifacts"]
    expected = baseline["artifacts"]
    require(all(actual.get(path) == pin for path, pin in expected.items()), "clean artifact mismatch")
    if kind != "proof":
        require(actual == expected, "clean artifact inventory mismatch")
    stage_hashes = {s["name"]: s["sha256"] for s in result["stages"]}
    for s in baseline["stages"]:
        if s["name"] != "link":  # Includes measured assembler/linker times.
            require(s["sha256"] == stage_hashes[s["name"]], "clean transcript mismatch in " + s["name"])


def storage_roots(paths):
    roots = sorted({p.resolve(strict=True) for p in paths}, key=lambda p: len(p.parts))
    return [p for p in roots if not set(p.parents).intersection(roots)]


def disk_usage(roots):
    # du walks volatile disposable build directories. Retry once on a disappearing
    # intermediate file. Missing roots, permission errors and persistent failures abort.
    for attempt in range(2):
        sample = subprocess.run(["/usr/bin/du", "-sk", *roots], capture_output=True, timeout=30,
                                env={"LC_ALL": "C"})
        if sample.returncode == 0:
            values = {Path(os.fsdecode(name)): int(size) for size, name in
                      (row.split(b"\t", 1) for row in sample.stdout.splitlines())}
            require(set(values) == set(roots), "incomplete storage measurement")
            total = sum(values.values())
            require(0 <= total < DISK_LIMIT, f"aggregate storage {total} KiB reaches the 20 GiB limit")
            return total
        if attempt or not all(b"No such file or directory" in line for line in sample.stderr.splitlines()):
            raise RuntimeError("du failed: " + os.fsdecode(sample.stderr).strip())


def processes():
    table = subprocess.check_output(["/bin/ps", "-axo", "pid=,ppid=,pgid=,rss=,lstart="],
                                    env={"LC_ALL": "C"}, timeout=3)
    rows = {}
    for row in table.splitlines():
        pid, parent, group, kib, born = row.split(maxsplit=4)
        rows[int(pid)] = (int(parent), int(group), int(kib), born)
    return rows


def family(rows, pid, known, groups):
    # A sampled session may outlive its leader. Keep its group while any member
    # is present, checking the leader's birth time against PID reuse.
    live = {p for p, (_, _, _, born) in rows.items() if known.get(p) == born}
    active_groups = {g for g, stamp in groups.items() if g not in rows or rows[g][3] == stamp}
    if pid in rows and (pid not in known or rows[pid][3] == known[pid]):
        live.add(pid)
    # Between fork and setsid a setup worker still shares the supervisor group.
    supervisor_group = os.getpgrp()
    active_groups.discard(supervisor_group)
    while True:
        active_groups.update(rows[p][1] for p in live if rows[p][1] != supervisor_group)
        children = {p for p, (ppid, pgid, _, _) in rows.items() if ppid in live or pgid in active_groups}
        if children <= live:
            break
        live.update(children)
    members = {rows[p][1] for p in live} - {supervisor_group}
    groups.clear()
    groups.update({g: rows[g][3] if g in rows else None for g in members})
    return {p: rows[p][3] for p in live}


def kill_tree(pid, known, groups):
    # Freeze spawning and re-enumerate children across sessions.
    for sig in (signal.SIGSTOP, signal.SIGKILL):
        known = family(processes(), pid, known, groups)
        for member in known:
            try:
                os.kill(member, sig)
            except ProcessLookupError:
                pass
    return known


def confirm_tree_gone(pid, known, groups):
    end = time.monotonic() + 5
    while time.monotonic() < end:
        known = family(processes(), pid, known, groups)
        if not known:
            return
        time.sleep(0.05)
    raise RuntimeError(f"descendant cleanup incomplete: {sorted(known)}")


def terminate_tree(process, known, groups):
    known = kill_tree(process.pid, known, groups)
    if process.poll() is None:
        process.kill()
    process.wait(timeout=5)
    confirm_tree_gone(process.pid, known, groups)


def supervise(argv, tmp, roots, out, deadline, measurement):
    from concurrent.futures import ThreadPoolExecutor
    start = time.monotonic()
    deadline = min(start + 1800, deadline)
    measurement.update(aggregate_storage_kib=disk_usage(roots), sampled_rss_bytes=0, rss_samples=0, storage_samples=1)
    processes()  # Check process visibility before starting a trial.
    env = dict(os.environ, TMPDIR=str(tmp))
    with out.open("xb") as transcript, ThreadPoolExecutor(max_workers=1) as pool:
        p = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=transcript, stderr=subprocess.STDOUT,
                             env=env, start_new_session=True)
        known, groups, sample, next_disk = {}, {}, None, time.monotonic()
        try:
            while True:
                rows = processes()
                known = family(rows, p.pid, known, groups)
                if known:
                    rss = max(rows[pid][2] * 1024 for pid in known)
                    measurement["sampled_rss_bytes"] = max(measurement["sampled_rss_bytes"], rss)
                    measurement["rss_samples"] += 1
                    require(rss < RSS_LIMIT, f"observed descendant RSS {rss} bytes")
                require(time.monotonic() < deadline, "wall limit reached")
                if sample and sample.done():
                    size = sample.result()
                    measurement["aggregate_storage_kib"] = max(measurement["aggregate_storage_kib"], size)
                    measurement["storage_samples"] += 1
                    sample, next_disk = None, time.monotonic() + 1
                if p.poll() is not None:
                    known = family(processes(), p.pid, known, groups)
                    require(not known, "descendants survived the trial")
                    break
                if sample is None and time.monotonic() >= next_disk:
                    sample = pool.submit(disk_usage, roots)
                time.sleep(0.2)
            for size in ([sample.result()] if sample else []) + [disk_usage(roots)]:
                measurement["aggregate_storage_kib"] = max(measurement["aggregate_storage_kib"], size)
                measurement["storage_samples"] += 1
            require(measurement["sampled_rss_bytes"] > 0 and time.monotonic() < deadline, "incomplete measurements or timeout")
            return p.returncode
        finally:
            try:
                if p.poll() is None or known.keys() - {p.pid}:
                    terminate_tree(p, known, groups)
            except (OSError, subprocess.SubprocessError):
                # If the process table becomes unavailable, stop the owned
                # groups from the last sample as well as the original session.
                for pgid in {p.pid, *groups}:
                    try:
                        os.killpg(pgid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                p.wait(timeout=5)
                raise
            finally:
                measurement.update(wrapper_status=p.returncode, outer_seconds=time.monotonic() - start)


def verify(cache, extra, archive, summary, trial_plan):
    inputs = manifest()
    frozen = b"".join(Path("evidence/K0.3.md").read_bytes().splitlines(keepends=True)[4:66])
    require(sha(frozen) == FROZEN, "the K0.3 frozen requirement has changed")
    step = Path("proof/k03/Step.v").read_text()
    require(re.findall(r"^Eval vm_compute in summary \(witness_run (\w+)\)\.$", step, re.M) == ["false", "true"]
            and MARK in step.splitlines()[684] and step.splitlines()[685].strip() == "reflexivity.",
            "fixed two-pending witnesses or x5 rejection changed")
    packet = sha(subprocess.check_output(["./dev", "packet", "K0.3"]))
    externals = re.findall(r"^Axiom (\w+) ", (cache / "checked/full/rv64d.v").read_text(), re.M)
    summary.update(base=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                   inputs=inputs, candidate_sha256=sha(json.dumps(inputs, sort_keys=True).encode()),
                   frozen_requirement_sha256=FROZEN, cache=str(cache), trials={}, checks={})
    with tempfile.TemporaryDirectory(prefix="k03-verify-") as tmp_name:
        tmp = Path(tmp_name).resolve()
        require(Path.cwd() not in tmp.parents, "select a TMPDIR outside the checkout")
        roots = storage_roots([cache.parent, archive.parent, tmp, *extra])
        summary["storage_roots"] = list(map(str, roots))
        print(f"candidate {summary['candidate_sha256']} ({len(inputs)} files)", flush=True)
        pin_argv = [sys.executable, "-I", "-B", "tools/k03_pins.py", str(cache)]
        pin_log = archive / "pins.log"
        with pin_log.open("xb") as stream:
            checked = subprocess.run(pin_argv, stdout=stream, stderr=subprocess.STDOUT, timeout=1800,
                                     env=dict(os.environ, TMPDIR=str(tmp)))
        summary["checks"]["pins"] = dict(argv=pin_argv, exit_code=checked.returncode, sha256=sha(pin_log.read_bytes()))
        require(checked.returncode == 0, "host pin verification failed, see pins.log")
        change = 0
        witness_images = {}
        for kind in trial_plan["trial_kinds"]:
            require(manifest() == inputs, "candidate changed between trials")
            argv = command(kind, cache)
            wrapper = archive / (kind + ".log")
            summary["current"] = current = dict(kind=kind, argv=argv, wrapper_log=wrapper.name)
            print(f"{kind} ...", flush=True)
            if kind == "mutation":
                change = time.monotonic()
            limit = change + 3600 if kind in ("mutation", "restore") else float("inf")
            status = supervise(argv, tmp, roots, wrapper, limit, current)
            output = wrapper.read_bytes()
            text = output.decode()
            run = Path(single(r"^Local trial only\. Inspect (.+)$", text))
            require(run.parent == archive.parent and run.name.startswith("K0.3-" + kind + "-"), "trial record path")
            current.update(run=run.name, wrapper_sha256=sha(output))
            require(single(r"^Process exit (-?\d+)\. Inspect the semantic outcome separately\.$", text)
                    == str(status), "recorded wrapper process exit")
            result, images = audit(run, kind, cache, inputs, packet, status, externals)
            require(Path(result["workdir"]).parent == tmp and not Path(result["workdir"]).exists(), "unexpected build directory")
            compare_trial(kind, result, images, summary["trials"], witness_images)
            if kind == trial_plan["obligations"]["witness"]:
                witness_images = images
            result["supervision"] = summary.pop("current")
            summary["trials"][kind] = result
            if kind == "restore":
                summary["change_through_restore_seconds"] = time.monotonic() - change
                require(summary["change_through_restore_seconds"] < 3600, "mutation/restoration wall limit")
            combined = f"{result['combined_closed']} combined closed" if kind in THREE_BUILD else "direct only"
            if kind == "mutation":
                combined = "Step and Universal rejected x5"
            print(f"  {run.name} exit {status}, {result['word']}, {result['direct_closed']}/{result['direct_reports']} "
                  f"direct closed, {combined}, {current['outer_seconds']:.1f}s", flush=True)
        for name, argv in [("check", ["./dev", "check"]), ("impact", ["./dev", "impact", "K0.3"]),
                           ("metrics", ["./dev", "metrics", "K0.3"])]:
            log = archive / (name + ".log")
            with log.open("xb") as output:
                status = subprocess.run(argv, stdout=output, stderr=subprocess.STDOUT, timeout=1800, check=False,
                                        env=dict(os.environ, TMPDIR=str(tmp))).returncode
            summary["checks"][name] = dict(argv=argv, exit_code=status, sha256=sha(log.read_bytes()))
            require(status == 0, f"{name} exited {status}")
            if name == "metrics":
                metrics = log.read_text()
                for kind in trial_plan["trial_kinds"]:
                    outcome = "nonzero" if kind == "mutation" else "zero"
                    count = single(rf"^{kind} {outcome} count=(\d+) total_seconds=[\d.]+$", metrics)
                    require(int(count) > 0, "missing local trial count for " + kind)
        require(manifest() == inputs, "candidate changed during replay")
        disk_usage(roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="read-only verified tool cache")
    parser.add_argument("--three-build", action="store_true",
                        help="run proof (including witness), mutation and restore (including clean replay)")
    parser.add_argument("--also-count", type=Path, action="extend", nargs="+", default=[],
                        help="additional setup archives or other evidence to include in 20 GiB")
    args = parser.parse_args()
    require(Path.cwd() == Path(__file__).resolve().parents[1], "run from the checkout root")
    require(sys.platform == "darwin", "the pinned host requires Darwin /usr/bin/time -l")
    cache = args.cache.resolve(strict=True)
    os.umask(0o077)
    evidence = Path.cwd() / ".evidence"
    require(not evidence.is_symlink() and subprocess.run(["git", "check-ignore", "-q", ".evidence/"]).returncode == 0
            and not subprocess.check_output(["git", "ls-files", "--", ".evidence"]), "expected ignored, untracked evidence")
    evidence.mkdir(mode=0o700, exist_ok=True)
    require(evidence.stat().st_uid == os.getuid() and evidence.stat().st_mode & 0o777 == 0o700, "evidence directory privacy")
    archive = Path(tempfile.mkdtemp(prefix="verify-k03-", dir=evidence))
    trial_plan = plan(args.three_build)
    summary = trial_plan.copy() if args.three_build else dict(schema=trial_plan["schema"], status=trial_plan["status"])
    print(f"evidence {archive}", flush=True)
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGHUP, interrupted)
    try:
        verify(cache, args.also_count, archive, summary, trial_plan)
        summary["status"] = "matched"
    except (Exception, KeyboardInterrupt) as exc:
        summary.update(status="failed", error=f"{type(exc).__name__}: {exc}")
        raise
    finally:
        report = archive / "summary.json"
        data = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode()
        report.write_bytes(data)
    if args.three_build:
        print("Three trials matched. Proof includes witness. Restore includes clean replay.")
    else:
        print("Five trials matched.")
    print(f"{report}\nSHA-256 {sha(data)}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (Exception, KeyboardInterrupt) as error:
        sys.exit(f"K0.3 verification failed: {error}")

