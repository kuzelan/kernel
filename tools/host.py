"""What differs between the systems that can replay the proofs. docs/replay.md has the instructions."""

import platform
import resource

# The official releases of Zig 0.14.1 and Lean 4.24.0: Zig's folder and the SHA-256 of the zig and lean executables.
RELEASES = {
    ("Darwin", "arm64"): ("zig-aarch64-macos-0.14.1",
                          "b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593",
                          "9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437"),
    ("Linux", "x86_64"): ("zig-x86_64-linux-0.14.1",
                          "9df4f1d2eaa7c6ee7649d0e13853ad40deed5d94e643e9ff2a2bab52ffd9feee",
                          "8fadc3ed92cc9decb94c96ee9c0876e91e03a3a5e69138f32114f02789e2766c"),
}
SYSTEM = platform.system(), platform.machine()
# Any other system gets the reference host's digests, which no executable of its own has.
ZIG_FOLDER, ZIG, LEAN = RELEASES.get(SYSTEM, RELEASES["Darwin", "arm64"])


def peak_rss(who):
    """Peak memory in bytes. macOS reports bytes and Linux KiB."""
    return resource.getrusage(who).ru_maxrss * (1024 if SYSTEM[0] == "Linux" else 1)
