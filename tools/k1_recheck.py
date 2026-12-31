"""Recheck all machine proofs together. Run in a K1.12 proof trial with CACHE LEAN."""

import argparse
from pathlib import Path
import re
import signal
import sys
import time
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_pins import CHECKED
from k03_verify import UNUSED, require, sha
import k05
import k05_externs
from k06_verify import exports
import k09
import k1_externs as universal
import k1_rocq
import k1_slot
import k1_verify
import k11_rocq
import proofs

UNIVERSAL = "9a99ab4dab2a8124757724136dc32e797d74d83fae25f26ef39cada5251e3f16"
RESTATED = {}  # The digest of Universal<file>.v for the fixed file of K1.12.


def check_names(sources, model, combined, compile_file):
    """The model and the other proofs are local. Ask Rocq about the libraries loaded before the Section."""
    own = [universal.rename(sources[key]) for key in universal.K1]
    other = [text for key, text in sources.items() if key not in universal.K1]
    k1_verify.check_names(own, [*other, *model])
    text = re.sub(r"\(\*.*?\*\)", "", "\n".join(own), flags=re.S)
    names = {n for match in k1_verify.DECLARED.findall(text) for n in match if n}
    names.update(n for cases in k1_verify.INDUCTIVE.findall(text) for n in re.findall(r"(?::=|\|)\s*(\w+)", cases))
    names.update(k05_externs.reports(text))
    libraries = re.findall(r"^(?:From \w+ )?Require (?!Import (?:rv64d_types|riscv_extras)\.).*\n", combined, re.M)
    probe = "".join(libraries) + "".join(f"Locate {name}.\n" for name in sorted(names))
    output = compile_file("UniversalNames", probe)
    clashes = names - set(re.findall(r"^No object of basename (\w+)$", output, re.M))
    require(not clashes, f"library names: {sorted(clashes)}")


def compare(direct, taken):
    """Every function in a direct report has to be an argument of the finished theorem. As in K0, a tactic may add others.

    Returns how many theorems take exactly those of their direct report."""
    exact = 0
    for name, needed in direct.items():
        actual = set(taken[universal.rename(name)])
        require(needed <= actual, f"{name}: missing functions {sorted(needed - actual)}")
        exact += needed == actual
    return exact


def audit(direct, externals, sources, output, compile_file):
    """Check the one closed term, the separate inhabitants and the obligations over fresh variables."""
    combined = sources["Universal"]
    names = re.findall(r"^About (\w+)\.", combined, re.M)
    taken = exports("Universal", output["Universal"], names, externals, 1 + len(externals))
    for key, bound in universal.PRIOR.driver.universal.bindings(externals).items():
        require(taken[key] == bound, "wrong binding: " + key)
    term = combined.split("Definition every_proof : list {T : Type & T} := [\n", 1)[1]
    uses, end, _ = term.partition("].\nPrint Assumptions every_proof.\n")
    proofs = re.findall(r"^  @existT Type \(fun T => T\) _ \(@(\w+)\);?$", uses, re.M)
    require(end and len(proofs) == len(uses.splitlines()), "incomplete report of all proofs")
    for key, obligations in universal.PRIOR.driver.RESTATED.items():
        taken.update(exports(key, output[key], obligations, externals, len(obligations)))
        proofs.extend(obligations)
    for name in universal.FIXED:
        key = "Universal" + name
        text = universal.restate(name, sources[name], externals, taken)
        actual = sha(text.encode())
        require(actual == RESTATED.get(key), f"changed generated source: {key} {actual}")
        obligations = k05_externs.reports(text)
        taken.update(exports(key, compile_file(key, text), obligations, externals, len(obligations)))
        proofs.extend(obligations)
    require(sorted(proofs) == sorted(map(universal.rename, direct)), "missing or duplicate proofs")
    exact = compare(direct, taken)
    print(f"{len(taken) - len(direct)} definitions, {exact} theorems with the functions of their direct report, "
          f"{len(direct) - exact} with more", flush=True)
    return len(proofs)


def replay(cache, lean, trial):
    """Reuse the image builds, model checks, witnesses and K0 obligations. Skip all direct compiles."""
    verifier = k11_rocq.add(k1_rocq.add(k1_slot.add(universal.PRIOR, None), None), None)
    step = verifier.driver
    sources = {}

    def compile_file(name, text):
        cwd, argv = k05.command(name, cache, lean, Path.cwd())
        path = cwd / (name + ".v")
        path.write_text(text)
        k05.check_source(name, path, text)
        return trial.run(name, argv, cwd)[1]

    def generate(model, files):
        result = universal.generate(model, files)
        check_names(files, (p.read_text() for p in (cache / CHECKED).glob("*.v")), result["Universal"], compile_file)
        pins = universal.PRIOR.generated(None) | {"Universal": UNIVERSAL}
        for name, text in result.items():
            actual = sha(text.encode())
            require(actual == pins[name], f"changed generated source: {name} {actual}")
        sources.update(files | result)
        return result

    step.universal = SimpleNamespace(generate=generate)
    step.STAGES = (*step.IMAGES, "Universal", *step.RESTATED)
    k09.replay(step, cache, lean, None, trial)
    externals = k05_externs.inventory((k05.MODEL / "rv64d.v").read_bytes())
    direct = verifier.dependencies([name for name in externals if name not in UNUSED], None)
    output = {key: (k03.BUILD / f"{key}.log").read_text() for key in ("Universal", *step.RESTATED)}
    return audit(direct, externals, sources, output, compile_file)


class Trial(k03.Trial):
    """Use the same per-file limit as the direct proofs."""
    def run(self, *args, **kwargs):
        signal.alarm(proofs.STUCK)
        try:
            return super().run(*args, **kwargs)
        finally:
            signal.alarm(0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    require(not Path(".git").exists() and Path.cwd().name.startswith("kuzelan-trial-")
            and args.cache.is_absolute() and args.lean.is_absolute(), "expected disposable copy and absolute pins")
    start = time.monotonic()
    signal.signal(signal.SIGALRM, proofs.stuck)
    signal.signal(signal.SIGTERM, k03.interrupted)
    k03.BUILD.mkdir()
    trial = Trial(args.cache)
    count = replay(args.cache, args.lean, trial)
    trial.sample_rss()
    print(f"{count} reports over 83 variables in {time.monotonic()-start:.0f} s, "
          f"peak RSS {trial.rss} bytes, storage {trial.disk} KiB")


if __name__ == "__main__":
    main()
