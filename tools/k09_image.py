"""K0.9 trial images and transcript audit. Run LEAN ZIG in a fresh trial copy."""

from functools import partial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k06_image
import k07_image

# The two admitted words at b+16, with separate fixed predictions.
WORDS = {"deny": bytes.fromhex("1303c001"), "allow": bytes.fromhex("1303d001")}
MACHINE = {case: bytes.fromhex("97120000 93d22200 9382f21f 7390023b") + word +
           bytes.fromhex("7310033a f323003b 732e003a 73002030") for case, word in WORDS.items()}
LOAD = k07_image.Pair(
    "k09", "window",
    {"linked": ("window", 0x80000000, "load_first"), "high": ("high", 0x87dfe000, "load_second")},
    MACHINE, bytes.fromhex("97020000 03a58200 7ada0d60"), 688, 8560,
    {"deny": "72041cf104a86016bf0b7a8665e44f5709f8543c7a3e739aff252da57b36506b",
     "allow": "8d6bffaf6016ac5cd24de58655144569b46a5e3d45767353d599b44e97401d11"},
    {"linked": {"deny": "767a9597690dfd6bff929583fc62a54277579010a241603f730b7a60152a729e",
                "allow": "7073c149b2abd1ba15aa4f5bc50c830a1a3da1b9d8d92752fa63f09e3b3a2756"},
     "high": {"deny": "786b2e581c0cc974f626bfd0de90d767670afcd672f9225c21d53eaa773237c2",
              "allow": "35bebeddd5deabd4bed4167ab912b5cb1c51daaf85276f71d163e306209b4ff0"}},
    "LoadFiles", ("k09/Pages.lean", "k09/Image.lean"), ("Pages.bases", "Pages.lookup_layout", "K09.linked_exact"))
FILES = Path("build/k09/LoadFiles.v")
audit_log = partial(k07_image.audit_log, pair=LOAD)


if __name__ == "__main__":
    k06_image.main("K0.9", FILES, partial(k07_image.build, pair=LOAD), audit_log)
