"""Check K0.11 inside a disposable ./dev copy. Use k11_verify.py for audit."""

import argparse
from pathlib import Path
import sys
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_verify import require, sha
import k04
import k07

CHECKED = Path("build/k11/Checked.lean")
EARLIER = ("proof/k01/Authority.lean", "proof/k02/Profile.lean")
SHARED, FACTS = "proof/k11/Shared.lean", "proof/k11/Facts.lean"
# The production condition, put into the shared premise.
CONTROLS = {"match": ("    g.1 < 256 ∧ g.2 < 256\n", "    g.1 < 256 ∧ g.2 < 256 ∧ g = matching x k\n")}


def source(control=None):
    """One Lean file. A control stops at Shared.lean: later proofs use the changed premise and would add errors."""
    names = (*EARLIER, SHARED, *(() if control else (FACTS,)))
    text = "\n".join(Path(name).read_text() for name in names)
    if control:
        before, after = CONTROLS[control]
        require(text.count(before) == 1, "expected one shared premise on grants")
        text = text.replace(before, after)
    return text


def rejected_at(text):
    """The last line of the last proof in Shared.lean, which is that of mismatched_checked."""
    lines = text.splitlines()
    start = lines.index("theorem mismatched_checked : Checked profile (mismatched .six) := by")
    require(lines[start + 2:start + 5] == ["  decide", "", "end K11"], "missing fixed proof")
    return start + 3


def rejection(text):
    return (f"{CHECKED}:{rejected_at(text)}:2: error: Tactic `decide` proved that the proposition\n"
            "  GrantsFormed (mismatched Case.six).grants\nis false\n")


def command(lean):
    return [lean, *k04.OPTIONS, CHECKED]


def replay(lean, control, trial):
    print("trial_root", Path.cwd(), flush=True)
    k04.pin(lean, k04.LEAN)
    CHECKED.parent.mkdir()
    text = source(control)
    with CHECKED.open("x") as target:
        target.write(text)
    k03.identify(CHECKED, sha(text.encode()))
    code, output = trial.run("check", command(lean), allow_rejection=control is not None)
    require(code == int(control is not None), "unexpected Lean status")
    if control:
        require(output.count("error") == 1 and output.endswith(rejection(text)), "expected only the grant part to fail")
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="the K0.3 installation, which only counts towards the storage")
    parser.add_argument("lean", type=Path)
    parser.add_argument("--control", choices=CONTROLS, help="require every shared grant to match its request")
    args = parser.parse_args()
    return k07.limited((args.cache, args.lean), lambda trial: replay(args.lean, args.control, trial))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        traceback.print_exc()
        sys.exit(2)  # Reserve 1 exclusively for the semantic rejection.
