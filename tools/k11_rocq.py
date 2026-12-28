"""K0.11's definitions in Rocq, in front of the machine proofs that tools/proofs.py checks."""

from pathlib import Path
from types import SimpleNamespace

from k03_pins import SWITCH
from k03_verify import require
import k05
import k05_externs

PROOF = Path("build/k11")
MODULES = ("Shared", "Handoff", "Sample", "Facts", "Instances")
# The production condition, put into the shared premise on grants.
BEFORE = "Some g => fst g < 256 /\\ snd g < 256 | None"
AFTER = "Some g => fst g < 256 /\\ snd g < 256 /\\ g = matching x k | None"


def sources(control):
    """The files in import order. The control stops at Sample.v, on which the later ones build."""
    match = control == "match"
    found = {name: Path(f"proof/k11/{name}.v").read_text() for name in MODULES[:3 if match else None]}
    if match:
        require(found["Shared"].count(BEFORE) == 1, "expected one shared premise on grants")
        found["Shared"] = found["Shared"].replace(BEFORE, AFTER)
    return found


def rejection(source, code, output):
    """Accept only that matched_checked holds and that the grants of mismatched_checked are decided to be false."""
    lines = source.splitlines()
    last = lines.index("Theorem mismatched_checked : Checked example_profile (mismatched Case6).") + 3
    require(lines[last:last + 2] == ["  decided.", "Qed."], "missing fixed proof")
    require(code == 1 and output == f'Closed under the global context\nFile "./Sample.v", line {last + 1}, characters '
            '2-9:\nError: Unable to unify "true" with "false".\n\n', "expected only the grant part to fail")


def add(verifier, control):
    """verifier has the names that proofs.replay needs for the other proofs. Return the same names for all proofs."""
    step, own = verifier.driver, sources(control)

    def command(name, cache, lean, root):
        if name not in own:
            return step.command(name, cache, lean, root)
        return PROOF, [cache / SWITCH / "bin/rocq", "c", "-q", "-R", root / k05.MODEL, "Riscv", "-R", ".", "K11",
                       name + ".v"]

    def reject(control, name, source, code, output):
        if name in own:
            rejection(source, code, output)
        else:
            step.rejection(control, name, source, code, output)

    def dependencies(arguments, control):
        """No theorem about the definitions may use anything unproved, not even a function of the model."""
        closed = [report for name, text in own.items() if not (control == "match" and name == "Sample")
                  for report in k05_externs.reports(text)]
        return verifier.dependencies(arguments, control) | dict.fromkeys(closed, set())

    driver = SimpleNamespace(**vars(step) | dict(
        CONTROLS={**step.CONTROLS, "match": ("Sample",)}, FOLDERS=(PROOF, *step.FOLDERS), command=command,
        sources=lambda *linked: own | step.sources(*linked), rejection=reject))
    return SimpleNamespace(driver=driver, MODULES=(*own, *verifier.MODULES), dependencies=dependencies)
