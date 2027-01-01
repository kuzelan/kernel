"""Check the machine proofs from K0.5 on and K0.11's definitions in a disposable ./dev copy. Compile what is new.

STORE keeps each compiled proof and its output under a digest of all that it depends on: source, imports, model,
flags and tools. The output is audited in every run, whether the proof was compiled or loaded.
"""

import argparse
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_pins import SWITCH
from k03_verify import UNUSED, require, sha
import k05
import k05_externs
import k05_image
from k06_verify import direct
import k1_rocq
import k1_slot
import k11_rocq
import k12_verify
import k2_rocq

STUCK = 2 * 60 * 60  # seconds for one file
# The assumption reports are compared by name, so an axiom with the name of a model function would pass.
# Rocq itself refuses a Variable or Hypothesis outside a section, unless a file switches off that warning.
UNPROVED = re.compile(r"\b(Axioms?|Parameters?|Conjectures?|Declare\s+Instance|Admitted|bypass_check|"
                      r"Unset\s+\w+\s+Checking|outside-section)\b")
# The audit reads a theorem's name up to an apostrophe and would take the report of x for that of x'.
PRIMED = re.compile(r"\b(?:Theorem|Lemma|Corollary|Proposition|Fact|Example|Remark)\s+\w+'")


def stuck(signum, frame):
    raise RuntimeError(f"stopped a file that was not finished after {STUCK} s, which does not refute its proof")


def prepare(cache):
    """Set out the pinned model. Return one digest for it and the tools."""
    with redirect_stdout(io.StringIO()) as pins:
        k03.prepare(cache, cache / SWITCH, k05.MODEL)
    print(pins.getvalue(), end="")
    return sha("".join(line.split()[0] for line in pins.getvalue().splitlines()).encode())


def key(argv, cwd, base):
    """A digest of all that one compiled file depends on. Rocq itself lists the source and the imports.

    A compiled import holds the digests of its own imports, so a change further up reaches this file too.
    """
    root = Path.cwd().resolve()
    listed = subprocess.run([argv[0], "dep", *argv[3:]], cwd=cwd, env=dict(HOME=str(root / k03.BUILD)),
                            capture_output=True, text=True, check=True)
    require(not listed.stderr and listed.stdout.count(": ") == 1, "unresolved imports: " + listed.stderr)
    needed = listed.stdout.split(": ")[1].split()
    paths = [Path(cwd, word).resolve() for word in needed if word.endswith((".v", ".vo"))]
    inputs = sorted([str(path.relative_to(root)), k03.digest(path)] for path in paths)
    flags = [str(part).replace(str(root), ".") for part in argv[1:]]
    return sha(json.dumps([base, flags, inputs]).encode())


def load(entry):
    """Return a stored object and its output, after checking that both belong to this key."""
    data, output = (entry / "proof.vo").read_bytes(), (entry / "output.log").read_bytes()
    record = json.loads((entry / "record.json").read_text())
    require(record == [entry.name, sha(data), sha(output)], f"damaged entry {entry}")
    return data, output.decode()


def keep(entry, data, output):
    """Store a compiled proof, or compare it with the one that is stored."""
    if not entry.exists():
        # An interrupted run leaves no entry, because the finished directory takes its name in one step.
        partial = Path(tempfile.mkdtemp(prefix="partial-", dir=entry.parent))
        (partial / "proof.vo").write_bytes(data)
        (partial / "output.log").write_text(output)
        (partial / "record.json").write_text(json.dumps([entry.name, sha(data), sha(output.encode())]))
        partial.rename(entry)
    require(load(entry) == (data, output), f"compiled again with another result: {entry}")


def build(step, files, control, commands, base, store, trial, fresh):
    """Return the output of each file, in import order, and the names of those that were compiled.

    Print the key and the object of each. A restored run has to print the same ones as the run before the change.
    """
    outputs, compiled = {}, []
    for name, source in files.items():
        cwd, argv = commands(name)
        path, obj = cwd / (name + ".v"), cwd / (name + ".vo")
        if not path.exists():  # The model's Config.v and the linked bytes are in place.
            path.write_text(source)
        k05.check_source(name, path, source)
        require(not UNPROVED.search(source), f"{name}: assumes something or switches off a check")
        require(not PRIMED.search(source), f"{name}: a theorem's name has an apostrophe")
        signal.alarm(STUCK)
        entry, reject = store / key(argv, cwd, base), name in step.CONTROLS.get(control, ())
        require(not (reject and entry.exists()), f"{name}: the control leaves this proof valid")
        if entry.exists() and not fresh:
            data, outputs[name] = load(entry)
            obj.write_bytes(data)
            print(outputs[name], end="")
            print(f"{name} loaded with the output of an earlier run", flush=True)
        else:
            code, output = trial.run(name, argv, cwd, allow_rejection=reject)
            compiled.append(name)
            if reject:
                require(not obj.exists(), f"{name}: object despite rejection")
                step.rejection(control, name, source, code, output)
                continue
            keep(entry, obj.read_bytes(), output)
            outputs[name] = output
        print(f"proof {name} {entry.name} {k03.digest(obj)}", flush=True)
    signal.alarm(0)
    return outputs, compiled


def replay(verifier, cache, lean, store, control, trial, fresh):
    """Link the images, build all proofs and audit their outputs. verifier has the names that k09_verify needs."""
    step, start = verifier.driver, time.monotonic()
    print("trial_root", Path.cwd(), flush=True)
    for path, source in step.assemblies(control).items():
        path.write_text(source)
    base = prepare(cache)
    for path in step.FOLDERS:
        path.mkdir()
    linked = []
    for name, (image, _) in step.IMAGES.items():
        _, output = trial.run(name, step.command(name, cache, lean, Path.cwd())[1])
        found = image.audit_log(output, lean, cache / k05.ZIG)
        require(found["case"] == step.cases(control)[name], f"{name}: wrong linked case")
        linked.append(image.FILES.read_bytes())
        require(linked[-1] == k05_image.linked_from_log(output), "linked transcription mismatch")
    files = step.sources(*linked)
    outputs, compiled = build(step, files, control, lambda name: step.command(name, cache, lean, Path.cwd()), base,
                              store, trial, fresh)
    require((len(outputs) < len(files)) == bool(control), "the control rejects nothing")

    for name in step.WITNESSED:
        step.witnesses(name, outputs[name], control)
    for name in outputs.keys() & step.CHECKED.keys():
        for theorem in step.CHECKED[name]:
            require(k03.checked(outputs[name], theorem), f"{name}: missing {theorem}")
    arguments = [name for name in k05_externs.inventory((k05.MODEL / "rv64d.v").read_bytes()) if name not in UNUSED]
    reports = direct(outputs, files, verifier.dependencies(arguments, control),
                     [name for name in verifier.MODULES if name in outputs])
    trial.sample_rss()
    trial.sample_disk()
    print(f"{len(files) - len(compiled)} loaded, {len(compiled)} compiled: {' '.join(compiled) or '-'}")
    print(f"{len(reports)} assumption reports as expected in {time.monotonic() - start:.0f} s, "
          f"peak RSS {trial.rss} bytes, storage {trial.disk} KiB", flush=True)
    return int(control is not None)


def step(control):
    prior = k12_verify.step(control if control in k12_verify.driver.CONTROLS else None)
    verifier = k1_slot.add(prior, control)
    verifier = k2_rocq.add(verifier, control)
    return k11_rocq.add(k1_rocq.add(verifier, control), control)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cache", "lean", "store"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--control", choices=("match", *k12_verify.driver.CONTROLS, *k1_rocq.CONTROLS,
                                              *k1_slot.CONTROLS, *k2_rocq.CONTROLS),
                        help="apply a control of K0.11, K0.12, K1 or K2")
    parser.add_argument("--fresh", action="store_true", help="compile every proof and compare it with the store")
    args = parser.parse_args()
    paths = args.cache, args.lean, args.store
    require(not Path(".git").exists() and Path.cwd().name.startswith("kuzelan-trial-")
            and all(path.is_absolute() for path in paths), "expected a disposable copy and absolute paths")
    require(args.store.is_dir() and Path.cwd() not in args.store.resolve().parents, "expected a store outside the copy")
    signal.signal(signal.SIGALRM, stuck)
    signal.signal(signal.SIGTERM, k03.interrupted)
    k03.BUILD.mkdir()
    trial = k03.Trial(args.cache)
    trial.roots.append(args.store.resolve())
    return replay(step(args.control), *paths, args.control, trial, args.fresh)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 for the rejection that a control has to cause.
