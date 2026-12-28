"""K0.10 trial images and transcript audit. Run LEAN ZIG in a fresh trial copy."""

from functools import partial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k04
import k06_image
import k07_image

# The words at b+24 and b+32 in the three admitted programs, with separate fixed predictions.
WORDS = {"normal": ("73901234", "6f00c000"), "drop": ("13000000", "6f00c000"), "early": ("73901234", "6f004000")}
MACHINE = {case: bytes.fromhex("73002030 f3920234 f3222034 63cc0200 f3221034 93824200" + saved + "13053012" + skip
                               + "b7420002 23b05200 f3220034 73002030") for case, (saved, skip) in WORDS.items()}
TIMER = k07_image.Pair(
    "k10", "timer",
    {"linked": ("timer", 0x80000000, "timer_first"), "high": ("high", 0x87dfe000, "timer_second")},
    MACHINE, bytes.fromhex("9302a002 73000000 97050000 6f000000"), 784, 8560,
    {"normal": "da91578414aa659db1cee6916c58ce401b549eb22a57ffe5f00091c8ee6cc3ec",
     "drop": "e467150bb547eb43a0c62fdaee968858ff73665a75dadcb12fe28c27b004dfb4",
     "early": "9f08bbf76089d1b530db38ed14cbed9b424ba53a1c85b2d68595d4763a9bccfa"},
    {"linked": {"normal": "08964538500c7e3fe75b286720677d3c437008d82a8fd876a93c68a018c69053",
                "drop": "dc5c1f5330d51369a6d5df3a6173eb7451ea870630450043a991412b2e5c80c2",
                "early": "6678e91210438ad0df80bdd06e186bf95e0138b672515dde3ad70cff3b1486a3"},
     "high": {"normal": "6f0628fe4ace3df95e6a85e44b0245f61229b208ffc327f3f7c46193d6fb6061",
              "drop": "c045e8067210516db6031e4e68fe5d8f72f0f66b146ea51ec18fe24a7ba01852",
              "early": "9a629ed7f555bc53e8b58f8e05cacf166150d4c91bf68f90280103a5ebe6aeef"}},
    "TimerFiles", ("k09/Pages.lean", "k10/Image.lean"), ("Pages.bases", "Pages.lookup_layout", "K10.linked_exact"))
OUT = Path("build/k10-image")  # the same trial has K0.9's files in build/k04
FILES = Path("build/k10/TimerFiles.v")
audit_log = partial(k07_image.audit_log, pair=TIMER)


if __name__ == "__main__":
    k04.OUT = OUT
    k06_image.main("K0.10", FILES, partial(k07_image.build, pair=TIMER), audit_log)
