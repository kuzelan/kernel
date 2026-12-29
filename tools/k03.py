"""Run a disposable K0.3 trial against the pinned installation."""

import argparse
from base64 import b64encode
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
import traceback
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import host


SOURCE = Path("proof/k03")
BUILD = Path("build")
PROOF = BUILD / "k03"
CONFIG = "14dd3d562307a2f2d76c60edefb8c4ee7c0d4d3aa530593ec3ecb7fa5f7a456f"
CONFIG_VO = "132d6b30ad704079198938969e251d1c10afd4510de242bd0d6df58b125a4932"
MODULES = ("Linked", "Effects", "Start", "Witness", "Step")
X5_RESULT = "K03 first_instruction_exact x5 result"
UNIVERSAL_REPORTS = 108 + 83


def digest(path):
    if path.is_dir():
        files = sorted(p for p in path.rglob("*") if p.is_file())
        listing = "".join(f"{digest(p)}  {p.relative_to(path)}\n" for p in files)
        return sha256(listing.encode()).hexdigest()
    return sha256(path.read_bytes()).hexdigest()


def identify(path, pin=None):
    actual = digest(path)
    print(actual, path, flush=True)
    if pin and actual != pin:
        raise ValueError(f"expected SHA-256 {pin} for {path}")


def built(cache):
    """What replay_setup.py built on another machine: its digests, by the reference host's. Empty on that host."""
    record = cache / "built.json"
    return json.loads(record.read_text()) if record.exists() else {}


def prepare(cache, switch, model):
    own = built(cache)
    identify(Path(sys.executable), None if own else "6cc907e4a022fefc843bcd93954eaf5a2cbfc77a095640bfadeeed96154190c5")
    for name, pin in {
        "bin/rocq": "c907e4c934e3148f9f6c51cfaff1ad9226d9c91b3a898ee27334af5552ac3113",
        "lib/coq": "d632de4582ec1ef21482d5b52f6797d344ba89e00aa010144b423e090ef15f1f",
        "lib/rocq-runtime": "d0fc573005bbc1d6cb1c998a49ce876497b2824ee9a8660dbe90191d6450bc43",
    }.items():
        identify(switch / name, own.get(pin, pin))
    generated = cache / "model/full"
    checked = cache / "checked/full"
    for name, pin in {
        "config.json": "2527418c748ee83ef06071a74e35d482e9538a395233bf74a577f53b82aa1875",
        "riscv_extras.v": "c05aef60052ccb293161c521c66c06a48c0693eaae4fca80048206445010e957",
        "rv64d_types.v": "c3df7dfcacde21d588b76d984a0c94002d9d15f5256ef765e15d28cc9c4696a2",
    }.items():
        identify(generated / name, pin)
        identify(checked / name, pin)
    identify(generated / "rv64d.v", "a408addbf5eef2f46b6f1adf02ccd9e8e255c631a595f95d8e02ee572f8b9999")
    identify(checked / "Config.v", CONFIG)
    identify(checked / "Config.vo", own.get(CONFIG_VO, CONFIG_VO))
    # Only these pinned dependencies enter the fresh load path. Recheck
    # Config.v in each trial, including its three assumption reports.
    model.mkdir()
    for name, pin in {
        "rv64d.v": "f793ebe3e5caadb839562f32c7480f2a8ad2607ccfa0d651d02e94ab1fe46729",
        "rv64d.glob": "5753c88e70ad2481f8eb056bef9b4f2028dfe0e254f8172d42d04643ecb95898",
        "riscv_extras.vo": "6c337085d2e1d915c3c4658cd47858c233af214b88e40801ba6798ffedf895da",
        "rv64d_types.vo": "08cf9c5ad0b84f238e6d0080febba27a38df77e7034eba749130c4f6219cf544",
        "rv64d.vo": "6abc9fe16d409e67f924acd24f4e86cfa80162e90162512a37bc3e2964965a30",
    }.items():
        shutil.copyfile(checked / name, model / name)
        identify(model / name, own.get(pin, pin))
    shutil.copyfile(SOURCE / "Config.v", model / "Config.v")
    identify(model / "Config.v", CONFIG)


def disk_kib(*roots):
    rows = subprocess.check_output(["/usr/bin/du", "-sk", *roots], env={}).splitlines()
    return sum(int(row.split()[0]) for row in rows)


class Trial:
    """One foreground job. Sample its process group and the shared storage."""

    def __init__(self, cache):
        self.fixed = disk_kib(cache)  # read-only throughout the trial
        evidence = cache.parent / ".evidence"
        self.roots = [evidence] if evidence.exists() else []
        if evidence not in Path.cwd().parents:
            self.roots.append(Path.cwd())
        self.disk = 0
        self.rss = 0
        self.sample_disk()

    def sample_disk(self):
        self.disk = max(self.disk, self.fixed + disk_kib(*self.roots))
        if self.disk >= 20 * 1024**2:
            raise RuntimeError(f"storage limit reached at {self.disk} KiB")

    def sample_rss(self, group=None):
        if group:
            rows = subprocess.check_output(["/bin/ps", "-axo", "pgid=,rss="], env={}).splitlines()
            for row in rows:
                pgid, kib = map(int, row.split())
                if pgid == group:
                    self.rss = max(self.rss, kib * 1024)
        self.rss = max(self.rss, host.peak_rss(resource.RUSAGE_SELF), host.peak_rss(resource.RUSAGE_CHILDREN))
        if self.rss >= 8 * 1024**3:
            raise RuntimeError(f"RSS limit reached at {self.rss} bytes")

    def run(self, label, command, cwd=Path("."), allow_rejection=False):
        print(f"cwd={cwd}", *command, flush=True)
        home = str(BUILD.resolve())
        env = dict(HOME=home, TMPDIR=home, LANG="en_US.UTF-8", LC_ALL="en_US.UTF-8")
        start = next_disk = time.monotonic()
        with (BUILD / f"{label}.log").open("x+b") as log:
            p = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                 stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                while p.poll() is None:
                    self.sample_rss(p.pid)
                    if time.monotonic() >= next_disk:
                        self.sample_disk()
                        next_disk = time.monotonic() + 1
                    time.sleep(0.1)
            finally:
                if p.poll() is None:
                    os.killpg(p.pid, signal.SIGKILL)
                code = p.wait()
                log.seek(0)
                output = log.read()
                sys.stdout.buffer.write(output)
                print(f"{label} exit={code} seconds={time.monotonic()-start:.6f} "
                      f"log_bytes={len(output)} sha256={sha256(output).hexdigest()}", flush=True)
        self.sample_rss()
        self.sample_disk()
        if code and not (allow_rejection and code == 1):
            raise subprocess.CalledProcessError(code, command)
        text = output.decode()
        if code == 0 and re.search(r"^Error:", text, re.M):
            raise ValueError(f"{label}: error diagnostic despite successful exit")
        return code, text


def bind_word():
    elf = (PROOF / "first.elf").read_bytes()
    # Trial directories are ephemeral. Preserve exact binary outputs in the log.
    for name in ("first.o", "first.elf"):
        identify(PROOF / name)
        print(name, "zlib+base64", b64encode(zlib.compress((PROOF / name).read_bytes())).decode())
    word = (PROOF / "word.bin").read_bytes()
    if len(word) != 4 or word != elf[4096:4100]:
        raise ValueError("word.bin differs from the four-byte load segment")
    source = ("From Stdlib Require Import ZArith. From stdpp Require Import bitvector.definitions. "
              "Local Open Scope Z_scope.\n")
    source += "".join(f"Definition linked{i} : bv 8 := Z_to_bv 8 0x{byte:02x}.\n"
                      for i, byte in enumerate(word))
    print(source, end="")
    (PROOF / "Linked.v").write_text(source)
    return word


def check_observations(label, output, word, mutate):
    pair = "5, 42" if mutate else "42, 6"
    expected = [f"Some (false, {pair}, 2147483652, 0)"] * 2
    expected.append(f"Some (4, 2147483648, {int.from_bytes(word, 'little')}, 4)")
    evaluations = list(re.finditer(r"^     = (.+)\n     : ", output, re.M))
    if [match[1] for match in evaluations] != expected:
        raise ValueError(f"{label}: unexpected witness results or fetch trigger payload")
    marker = output.find(X5_RESULT)
    if marker >= 0 and evaluations[-1].end() >= marker:
        raise ValueError(f"{label}: witness and fetch trigger must precede the x5 check")


def checked(output, name):
    return re.search(rf"^{name}[ \t]*\n[ \t]+:", output, re.M) is not None


def check_direct_reports(path, output, count, externals):
    names = re.findall(r"^Print Assumptions (\w+)\.$", path.read_text(), re.M)
    blocks = re.split(r"^(Axioms:|Closed under the global context)$", output, flags=re.M)
    if len(names) != count or len(set(names)) != count or len(blocks) != 1 + 2 * count:
        raise ValueError(f"{path.name}: incomplete assumption reports")
    reports = {}
    for name, heading, body in zip(names, blocks[1::2], blocks[2::2], strict=True):
        axioms = re.findall(r"^([\w'.]+)[ \t]+:", body, re.M) if heading == "Axioms:" else []
        if heading == "Axioms:" and (
            not axioms or len(set(axioms)) != len(axioms) or set(axioms) - externals
        ):
            raise ValueError(f"{path.name}: unexpected assumptions for {name}")
        reports[name] = set(axioms)

    # Match the known direct model dependencies of the two new fragments.
    used = externals - {
        "__TraceMemoryRead", "__TraceMemoryWrite", "plat_term_read", "read_mem_",
        "read_mem_exclusive_", "read_mem_ifetch_", "vtr_mnemonic_backwards",
        "vtr_mnemonic_backwards_matches", "write_mem_", "write_mem_exclusive_",
    }
    active = used - {"valid_reservation"}
    required = {
        "reply_exact": set(), "run_forces": set(), "forced_bound": set(),
        "forced_unique": set(), "run_maximal": set(), "maximal_step": used,
        "aligned_fetch_path": set(), "trigger_disabled": set(),
        "active_with_trigger": active, "fetch_trigger_exact": active,
    }
    if path.stem == "Replay":
        required.update(exact_sites=used, guarded_exact_sites=used)
    else:
        required["first_instruction_exact"] = used
    for name, assumptions in required.items():
        if reports.get(name) != assumptions:
            raise ValueError(f"{path.name}: missing or unexpected report for {name}")


def check_rejection(path, code, output):
    source = path.read_text().splitlines()
    location = [line + 2 for line, text in enumerate(source)
                if text.strip() == f'idtac "{X5_RESULT}".']
    rejection = re.search(
        rf'{X5_RESULT}\nFile "(?:\./)?{re.escape(path.name)}", line (\d+), '
        r'characters \d+-\d+:\nError:\s*(?:In environment\n(?:[^\n]*\n)*?)?'
        r'Unable to unify "42" with "5"\.\s*\Z',
        output,
    )
    if (
        code != 1 or output.count(X5_RESULT) != 1 or output.count("Error:") != 1
        or path.with_suffix(".vo").exists() or not rejection
        or location != [int(rejection[1])] or source[location[0] - 1].strip() != "reflexivity."
    ):
        raise ValueError(f"{path.name}: missing first_instruction_exact x5 rejection")


def replay(args, trial):
    switch = args.cache / "rocq/opam/k03"
    zig = args.cache / "binutils" / host.ZIG_FOLDER / "zig"
    model = BUILD / "model"
    prepare(args.cache, switch, model)
    python = [sys.executable, "-I", "-B"]
    link = Path("tools/k03_link.py")
    identify(link, "dd7d41125a571789756499c117076d92d8d1c3ac602866f02d8127a45db169a9")
    trial.run("link", [*python, link, zig] + (["--mutate"] if args.mutate else []))
    word = bind_word()
    rocq = [switch / "bin/rocq", "c", "-q", "-R"]
    trial.run("Config", [*rocq, ".", "Riscv", "Config.v"], model)
    identify(model / "Config.vo", built(args.cache).get(CONFIG_VO, CONFIG_VO))

    def compile_module(name, allow_rejection=False):
        path = PROOF / f"{name}.v"
        identify(path)
        code, output = trial.run(name, [*rocq, model.resolve(), "Riscv", "-R", ".", "K03", path.name],
                                 PROOF, allow_rejection=allow_rejection)
        if not code:
            identify(path.with_suffix(".vo"))
        return code, output

    for name in MODULES[:-1]:
        if name != "Linked":
            shutil.copyfile(SOURCE / f"{name}.v", PROOF / f"{name}.v")
        compile_module(name)

    step = PROOF / "Step.v"
    shutil.copyfile(SOURCE / step.name, step)
    callbacks = Path("tools/k03_callbacks.py")
    identify(callbacks, "2e08ea87b3405b716256c1fa1dab3c466b1f8340f93724cae9848b623d2bbbd2")
    identify(SOURCE / "Callbacks.v")
    trial.run("callbacks", [*python, callbacks])
    coverage = Path("tools/k03_coverage.py")
    identify(coverage, "be64ce283c6dbb6d9cbe4d891bf301912173e1e48088e9b8427be243aec83699")
    identify(SOURCE / "Coverage.v", "978d8e9c5b867260433b64c37eb2f717a21d611924224ef84792c501eace2ab8")
    trial.run("coverage", [*python, coverage])
    identify(PROOF / "Guard.v", "943893b1f1148ee43897661c1efed4a90868285f89a27bc3c16152ab4cc920e5")
    compile_module("Lifted")
    _, replay_output = compile_module("Replay")
    check_observations("Replay", replay_output, word, args.mutate)
    for name in ("exact_sites", "guarded_exact_sites"):
        if not checked(replay_output, name):
            raise ValueError(f"Replay: missing checked {name} statement")
    externals = set(re.findall(r"^Axiom (\w+) ", (model / "rv64d.v").read_text(), re.M))
    if len(externals) != 83:
        raise ValueError("unexpected external declarations in pinned model")
    check_direct_reports(PROOF / "Replay.v", replay_output, 64, externals)

    code, output = compile_module("Step", allow_rejection=args.mutate)
    check_observations("Step", output, word, args.mutate)
    if args.mutate:
        check_rejection(step, code, output)
    else:
        for name in ("first_instruction_exact", "maximal_step", "aligned_fetch_path",
                     "trigger_disabled", "active_with_trigger", "fetch_trigger_exact"):
            if not checked(output, name):
                raise ValueError(f"Step: missing checked {name} statement")
        check_direct_reports(step, output, 33, externals)

    if args.universal:
        script = Path("tools/k03_externs.py")
        identify(script, "02470714d8830dc98fa37f3e01474b8372ca5b0e4c8ef8aa96c2365853bb73a3")
        target = BUILD / "universal"
        proofs = [PROOF / f"{name}.v" for name in MODULES]
        trial.run("externs", [*python, script, model, target, model / "Config.v", *proofs])
        universal = target / "Universal.v"
        code, report = trial.run("Universal", [*rocq, ".", "Riscv", universal.name], target,
                                 allow_rejection=args.mutate)
        check_observations("Universal", report, word, args.mutate)
        if not checked(report.partition(X5_RESULT)[0], "guarded_exact_sites"):
            raise ValueError("Universal: missing guarded_exact_sites before the x5 check")
        if args.mutate:
            check_rejection(universal, code, report)
        else:
            identify(universal.with_suffix(".vo"))
            for name in ("try_step", "maximal_step", "exact_sites",
                         "guarded_exact_sites", "first_instruction_exact"):
                if report.splitlines().count(f"Expands to: Constant Riscv.Universal.{name}") != 1:
                    raise ValueError(f"Universal: missing exported {name} statement")
            if "Axioms:" in report or report.splitlines().count(
                "Closed under the global context"
            ) != UNIVERSAL_REPORTS:
                raise ValueError("Universal: incomplete or unresolved assumption reports")

    # Apply the independent artifact oracle after checking all runs on actual bytes.
    if word != bytes.fromhex("13 03 a0 02" if args.mutate else "93 02 a0 02"):
        raise ValueError("unexpected linked instruction")
    return int(args.mutate)


def interrupted(signum, frame):
    raise RuntimeError(f"trial interrupted by signal {signum}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--universal", action="store_true")
    args = parser.parse_args()
    if Path(".git").exists() or BUILD.exists() or not args.cache.is_absolute():
        parser.error("expected a fresh disposable copy and absolute cache path")
    args.cache = args.cache.resolve(strict=True)
    os.umask(0o077)
    start = time.monotonic()
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.alarm(1800)
    trial = Trial(args.cache)
    try:
        BUILD.mkdir()
        return replay(args, trial)
    finally:
        print(f"trial seconds={time.monotonic()-start:.6f} peak_rss_bytes={trial.rss} "
              f"sampled_storage_kib={trial.disk} build_kib={disk_kib(BUILD)}", flush=True)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        # Preserve diagnostics. Reserve status 1 for the named semantic failure.
        traceback.print_exc()
        sys.exit(2)
