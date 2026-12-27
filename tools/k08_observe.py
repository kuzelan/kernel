"""K0.8 QEMU runs and transcript audit. Run QEMU ZIG in a trial copy after k07_image.py.

The client only reads. The same session function drives the live run and the audit of its recorded replies.
"""

import argparse
import json
from pathlib import Path
import re
import socket
import subprocess
import sys
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import k04
from k05_image import require, sha
from k07_image import LINKS

TRACES = Path("build/k08/Traces.v")
QEMU = "19ca5cf173461c190752a15d1e078117862f5d9335cceb034fab9392ee3c7d40"
SETUP_ENTRY = 0x80100000
SETUP_OBJECT = "d35a2c1ccad5798efa544ef405d77ad18fb048c74650080bf36a3d4b6e02fe62"
SETUP = {"linked": "fee2ccc3540ad90bcdba4d02ac9a6169a0551b1e457218ca36397b77f2493d45",
         "high": "ef7a7ed39476c73d1f1f13b6d1d2546438c680511db796f34d4fd1cd303d84fb"}
# The K0.2 launch with num-triggers=0 added. The image and the setup program are loaded separately.
CPU = ("rv64i,priv_spec=v1.12.0,u=on,zicsr=on,zifencei=on,sdtrig=off,pmp=on,mmu=off,svbare=on,num-pmp-regions=16,"
       "pmp-granularity=4,pmu-mask=0,debug=off,num-triggers=0")
MACHINE = ("-machine virt,acpi=off,aclint=off,aia=none,iommu-sys=off -accel tcg,thread=single "
           "-icount shift=0,align=off,sleep=off -smp 1 -m 128M -bios none -nodefaults -no-user-config -nic none "
           "-display none -serial none -parallel none -monitor none -no-reboot -S").split()

PC, PRIVILEGE, CSR = 32, 33, 34  # The debug stub's register numbers. CSR n is CSR+n.
CSRS = dict(mstatus=0x300, mcause=0x342, mepc=0x341, mtval=0x343, mscratch=0x340, minstret=0xb02, mtvec=0x305,
            mie=0x304, mip=0x344, misa=0x301, mhartid=0xf14, menvcfg=0x30a, mcounteren=0x306, mcountinhibit=0x320,
            pmpcfg0=0x3a0, pmpcfg2=0x3a2, **{f"pmpaddr{i}": 0x3b0 + i for i in range(16)})
FIELDS = {"pc": PC, "privilege": PRIVILEGE, **{f"x{i}": i for i in range(32)},
          **{name: CSR + number for name, number in CSRS.items()}}
START_ONLY = {**{f"mhpmevent{i}": (0x320 + i, 0) for i in range(3, 32)}, "mvendorid": (0xf11, 0),
              "marchid": (0xf12, 42), "mimpid": (0xf13, 0), "mconfigptr": (0xf15, 0)}
START_MEMORY = {"msip": (0x2000000, 4), "mtimecmp": (0x2004000, 8)}
REFUSED = dict(medeleg=0x302, mideleg=0x303, satp=0x180, tselect=0x7a0, tdata1=0x7a1)
STEPS, PAGES, BLOCK = 500, 8192, 1024
# QEMU's own remarks about an idle clock and the packet that ends the run. Anything else fails.
REMARKS = {"warning: icount sleep disabled and no active timers", "QEMU: Terminated via GDBstub"}


def session(ask, base):
    """Return the trace and both memory recordings. ask sends one packet and returns its reply."""
    def number(reply, size, what):
        require(re.fullmatch(rf"[0-9a-f]{{{2 * size}}}", reply), f"no value for {what}: {reply[:20]}")
        return int.from_bytes(bytes.fromhex(reply), "little")

    def register(index, what):
        return number(ask(f"p{index:x}"), 8, what)

    def feature(name):
        text = ""
        while True:
            reply = ask(f"qXfer:features:read:{name}:{len(text):x},{BLOCK:x}")
            require(reply[:1] in ("l", "m"), f"feature {name}")
            text += reply[1:]
            if reply[0] == "l":
                return text

    def step():
        require(re.match(r"T05|S05", ask("s")), "step did not stop normally")

    def state():
        return [register(index, name) for name, index in FIELDS.items()]

    def pages():
        data = [ask(f"m{base + o:x},{BLOCK:x}") for o in range(0, PAGES, BLOCK)]
        require(all(re.fullmatch(rf"[0-9a-f]{{{2 * BLOCK}}}", block) for block in data), "memory reply")
        data = bytes.fromhex("".join(data))
        return [int.from_bytes(data[i:i+8], "little") for i in range(0, PAGES, 8)]

    require("qXfer:features:read+" in ask("qSupported"), "register descriptions")
    require(re.match(r"T05|S05", ask("?")), "hart is not stopped")
    for setting in ("Qqemu.sstep=1", "Qqemu.PhyMemMode:1"):
        require(ask(setting) == "OK", f"refused {setting}")
    included = re.findall(r'href="([\w.-]+)"', feature("target.xml"))
    described = "".join(feature(name) for name in included)
    for name, csr in (CSRS | {name: csr for name, (csr, _) in START_ONLY.items()}).items():
        require(re.search(rf'<reg name="{name}" [^>]*regnum="{CSR + csr}"', described), f"number of {name}")
    require(described.count('name="priv"') == 1, "privilege register")

    require(register(PC, "pc") == SETUP_ENTRY and register(PRIVILEGE, "privilege") == 3, "setup entry")
    steps = 0
    while register(PC, "pc") != base:
        require(steps < STEPS, "setup did not reach the image")
        step()
        steps += 1
    for name, csr in REFUSED.items():
        require(re.fullmatch(r"E[0-9a-f]{2}", ask(f"p{CSR + csr:x}")), f"{name} is readable")
    for name, (csr, value) in START_ONLY.items():
        require(register(CSR + csr, name) == value, f"start value of {name}")
    for name, (address, size) in START_MEMORY.items():
        require(number(ask(f"m{address:x},{size:x}"), size, name) == 0, f"start value of {name}")
    before, trace = pages(), [state()]
    for _ in range(9):
        step()
        trace.append(state())
    return dict(trace=trace, before=before, after=pages(), setup_steps=steps)


def exchange(run):
    """The control. Swap the PC before the trap and the PC at trap entry, and nothing else."""
    trace = [list(row) for row in run["trace"]]
    require(trace[2][0] != trace[3][0], "nothing to exchange")
    trace[2][0], trace[3][0] = trace[3][0], trace[2][0]
    return run | {"trace": trace}


def traces_source(runs):
    text = "From Stdlib Require Import ZArith List Lia.\nImport ListNotations.\nLocal Open Scope Z_scope.\n"
    for name, (_, _, prefix) in LINKS.items():
        rows = ";\n  ".join("[" + "; ".join(map(str, row)) + "]" for row in runs[name]["trace"])
        text += f"Definition {prefix}_trace := [\n  {rows}].\n"
        for part in ("before", "after"):
            text += f"Definition {prefix}_{part} := [{'; '.join(map(str, runs[name][part]))}].\n"
    return text


def launch(qemu, image, setup, fd):
    return [str(qemu), *MACHINE, "-cpu", CPU, "-kernel", image, "-device", f"loader,file={setup},cpu-num=0",
            "-chardev", f"socket,id=gdb0,fd={fd}", "-gdb", "chardev:gdb0"]


def converse(sock, replies):
    """The debug protocol over one socket. Record every packet and its reply."""
    stream = sock.makefile("rb")

    def ask(packet):
        sock.sendall(b"$" + packet.encode() + b"#%02x" % (sum(packet.encode()) % 256))
        require(stream.read(1) == b"+" and stream.read(1) == b"$", "QEMU closed the connection or sent no reply")
        body = b""
        while (byte := stream.read(1)) != b"#":
            require(byte, "QEMU closed the connection")
            body += byte
        require(int(stream.read(2), 16) == sum(body) % 256, "reply checksum")
        sock.sendall(b"+")
        replies.append([packet, body.decode("ascii")])
        return replies[-1][1]
    return ask


def observe(qemu, name, setup):
    file, base, _ = LINKS[name]
    k04.pin(qemu, QEMU)
    ours, theirs = socket.socketpair()
    argv = launch(qemu, f"{file}.elf", setup, theirs.fileno())
    replies, start = [], time.monotonic()
    process = subprocess.Popen(argv, cwd=k04.OUT, env={}, pass_fds=[theirs.fileno()], stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    theirs.close()
    timer = threading.Timer(60, process.kill)
    timer.start()
    try:
        run = session(converse(ours, replies), base)
        ours.sendall(b"$k#6b")
        output, _ = process.communicate()
    finally:
        timer.cancel()
        process.kill()
        process.wait()
        ours.close()
    remarks = {line.partition(": ")[2] for line in output.decode().splitlines()}
    require(process.returncode == 0 and remarks <= REMARKS, f"QEMU ended with {process.returncode}: {output[:200]}")
    print("run", name, json.dumps(dict(
        argv=argv, qemu_sha256=QEMU, image_sha256=sha((k04.OUT / f"{file}.elf").read_bytes()),
        setup_sha256=sha((k04.OUT / setup).read_bytes()), seconds=round(time.monotonic() - start, 3), replies=replies)))
    return run


def build_setup(zig, deadline):
    (k04.OUT / "setup.s").write_bytes((ROOT / "proof/k08/setup.s").read_bytes())
    k04.stage("setup-assemble", [
        zig, "-cc1as", "-triple", "riscv64-unknown-elf", "-target-cpu", "generic-rv64", "-target-feature", "-c",
        "-target-feature", "-relax", "-target-abi", "lp64", "-filetype", "obj", "-o", "setup.o", "setup.s"], deadline)
    require(sha(k04.artifact("setup.o")) == SETUP_OBJECT, "setup object")
    for name, (file, base, _) in LINKS.items():
        k04.stage(f"setup-{file}-link", [
            zig, "ld.lld", "-m", "elf64lriscv", "--threads=1", "--no-relax", "--build-id=none", "--fatal-warnings",
            "--strip-all", f"--defsym=image={base:#x}", "-T", "../../proof/k08/setup.ld",
            "-o", f"setup-{file}.elf", "setup.o"], deadline)
        require(sha(k04.artifact(f"setup-{file}.elf")) == SETUP[name], f"setup program for {file}")


def audit_log(log, qemu, images):
    """Replay the recorded replies through the session. images gives each audited image digest."""
    runs = {}
    for name, (file, base, _) in LINKS.items():
        found = re.findall(rf"^run {name} (.+)$", log, re.M)
        require(len(found) == 1, f"one run of {name}")
        record = json.loads(found[0])
        fd = re.search(r"fd=(\d+)", " ".join(record["argv"]))
        require(fd and record["argv"] == launch(qemu, f"{file}.elf", f"setup-{file}.elf", fd[1]), f"launch of {name}")
        require((record["qemu_sha256"], record["image_sha256"], record["setup_sha256"]) ==
                (QEMU, images[f"{file}.elf"], SETUP[name]), f"files of {name}")
        require(0 < record["seconds"] < 60, f"time of {name}")
        replies = iter(record["replies"])

        def ask(packet):
            sent, reply = next(replies, (None, None))
            require(sent == packet, f"recorded packet {sent}, expected {packet}")
            return reply

        runs[name] = session(ask, base)
        require(next(replies, None) is None, "unexpected recorded packets")
    require(len(re.findall(r"^run ", log, re.M)) == len(LINKS), "unexpected run")
    return runs


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qemu", type=Path)
    parser.add_argument("zig", type=Path)
    args = parser.parse_args()
    require(Path.cwd() == ROOT and not Path(".git").exists() and k04.OUT.is_dir() and TRACES.parent.is_dir()
            and not TRACES.exists(), "expected a trial copy with built images")
    k04.pin(args.zig, k04.ZIG)
    build_setup(args.zig, start + 300)
    runs = {name: observe(args.qemu, name, f"setup-{file}.elf") for name, (file, _, _) in LINKS.items()}
    TRACES.write_text(traces_source(runs))


if __name__ == "__main__":
    main()
