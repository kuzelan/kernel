"""Synthetic K0.8 observer controls. No QEMU in these tests."""

import json
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k08_observe as observer
from k08_observe import CSR, CSRS, FIELDS, LINKS, REFUSED, START_ONLY

ALLOWED = (r"qSupported|\?|qXfer:features:read:[\w.-]+:[0-9a-f]+,[0-9a-f]+|Qqemu\.sstep=1|Qqemu\.PhyMemMode:1"
           r"|p[0-9a-f]+|m[0-9a-f]+,[0-9a-f]+|s")
BASE = {name: base for name, (_, base, _) in LINKS.items()}


def states(base):
    """The setup entry and the ten states from the specification, with 62 instructions counted before the image."""
    t, u = base + 4, base + 4096
    pcs = [base, u, u + 4, t, t + 4, t + 8, t + 12, t + 16, u + 8, u + 12]
    rows = []
    for k, pc in enumerate(pcs):
        machine = k == 0 or 3 <= k <= 7
        row = {f"x{i}": i for i in range(31)} | {"x31": base, "pc": pc, "privilege": 3 * machine}
        row |= dict.fromkeys(CSRS, 0) | dict(
            mstatus=0x200000000 if machine else 0x200000080, mcause=8 if k > 2 else 2**63 + 7, mtval=int(k < 3),
            mepc=u if k < 3 else u + 4 if k < 6 else u + 8, mscratch=0x5a5aa5a55a5aa5a5,
            minstret=62 + (k if k < 3 else k - 1), mtvec=t, mip=0x80, misa=0x8000000000100100, pmpcfg0=0x1d,
            pmpaddr0=u // 4 + 511)
        row |= {"x5": 42 if k > 1 else 5, "x11": u + 8 if k > 8 else 11}
        row["x10"] = {4: u + 4, 5: u + 8, 6: u + 8}.get(k, 10 if k < 4 else 291)
        rows.append(row)
    return [rows[0] | {"pc": observer.SETUP_ENTRY}, *rows]


class Stub:
    """Answer the debug protocol from fixed states, as QEMU does. Changes replace single replies."""

    def __init__(self, base, **changes):
        self.base, self.rows, self.now, self.sent = base, states(base), 0, []
        self.start = {CSR + csr: value for csr, value in START_ONLY.values()}
        self.changes = changes
        described = "".join(f'<reg name="{name}" bitsize="64" regnum="{CSR + csr}" type="int"/>'
                            for name, csr in (CSRS | {n: csr for n, (csr, _) in START_ONLY.items()}).items())
        self.features = {"target.xml": '<xi:include href="virtual.xml"/><xi:include href="csr.xml"/>',
                         "virtual.xml": '<reg name="priv" bitsize="64"/>', "csr.xml": described}
        self.memory = bytearray(8192)

    def __call__(self, packet):
        self.sent.append(packet)
        if packet in self.changes:
            return self.changes[packet]
        word = lambda value, size=8: value.to_bytes(size, "little").hex()
        if packet == "qSupported":
            return "PacketSize=20020;qXfer:features:read+"
        if packet in ("?", "s"):
            self.now += packet == "s"
            return "T05thread:01;"
        if packet.startswith("Qqemu."):
            return "OK"
        if packet.startswith("qXfer"):
            _, _, _, name, span = packet.split(":")
            start, size = (int(n, 16) for n in span.split(","))
            part = self.features[name][start:start + size]
            return ("m" if start + size < len(self.features[name]) else "l") + part
        if packet[0] == "m":
            address, size = (int(n, 16) for n in packet[1:].split(","))
            if address < self.base:
                return word(0, size)
            return self.memory[address - self.base:address - self.base + size].hex()
        index = int(packet[1:], 16)
        if index in {CSR + csr for csr in REFUSED.values()}:
            return "E14"
        name = next((name for name, number in FIELDS.items() if number == index), None)
        return word(self.start[index] if name is None else self.rows[self.now][name])


class Sessions(unittest.TestCase):
    def rejected(self, reason, stub):
        with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
            observer.session(stub, stub.base)

    def test_reads_every_state_and_only_reads(self):
        for name, base in BASE.items():
            stub = Stub(base)
            run = observer.session(stub, base)
            self.assertEqual(run["trace"], [[row[field] for field in FIELDS] for row in states(base)[1:]])
            self.assertEqual((len(FIELDS), run["setup_steps"]), (66, 1))
            self.assertEqual((run["before"], run["after"]), ([0] * 1024, [0] * 1024))
            self.assertEqual(stub.sent.count("s"), 10)
            for packet in stub.sent:
                self.assertTrue(re.fullmatch(ALLOWED, packet), packet)

    def test_failures_are_not_observations(self):
        base = BASE["high"]
        for name, reply, reason in (
            ("qSupported", "PacketSize=20020", "register descriptions"),
            ("Qqemu.sstep=1", "E22", "refused Qqemu.sstep=1"),  # interrupts would stay masked
            ("Qqemu.PhyMemMode:1", "", "refused Qqemu.PhyMemMode:1"),
            ("s", "W00", "step did not stop normally"),
            (f"p{CSR + 0x302:x}", "00" * 8, "medeleg is readable"),
            (f"p{CSR + 0x7a0:x}", "00" * 8, "tselect is readable"),
            (f"p{CSR + 0xf12:x}", "2b" + "00" * 7, "start value of marchid"),
            (f"p{CSR + 0x33f:x}", "01" + "00" * 7, "start value of mhpmevent31"),
            (f"p{CSR + 0x342:x}", "E14", "no value for mcause"),
            (f"p{CSR + 0x342:x}", "08", "no value for mcause"),
            ("p21", "", "no value for privilege"),
            ("m2004000,8", "01" + "00" * 7, "start value of mtimecmp"),
            (f"m{base + 7168:x},400", "00", "memory reply"),
        ):
            self.rejected(reason, Stub(base, **{name: reply}))
        for name, csr in (("mepc", 0x341), ("marchid", 0xf12)):
            stub = Stub(base)
            stub.features["csr.xml"] = stub.features["csr.xml"].replace(f'regnum="{CSR + csr}"', 'regnum="1"')
            self.rejected(f"number of {name}", stub)
        stub = Stub(base)
        stub.rows = [stub.rows[0]] * 600  # the setup program never arrives
        self.rejected("setup did not reach the image", stub)

    def test_exchange_changes_two_values(self):
        run = observer.session(Stub(BASE["linked"]), BASE["linked"])
        other = observer.exchange(run)
        changed = [(k, i, a, b) for k, (row, new) in enumerate(zip(run["trace"], other["trace"], strict=True))
                   for i, (a, b) in enumerate(zip(row, new, strict=True)) if a != b]
        self.assertEqual(changed, [(2, 0, 0x80001004, 0x80000004), (3, 0, 0x80000004, 0x80001004)])
        self.assertEqual({key for key in run if run[key] != other[key]}, {"trace"})
        run["trace"][2][0] = run["trace"][3][0]
        with self.assertRaisesRegex(ValueError, "nothing to exchange"):
            observer.exchange(run)


class Transcripts(unittest.TestCase):
    def setUp(self):
        self.images = {f"{file}.elf": file for file, _, _ in LINKS.values()}
        self.runs, self.records = {}, {}
        for name, (file, base, _) in LINKS.items():
            stub, replies = Stub(base), []

            def ask(packet):
                replies.append([packet, stub(packet)])
                return replies[-1][1]

            self.runs[name] = observer.session(ask, base)
            self.records[name] = dict(
                argv=observer.launch("qemu", f"{file}.elf", f"setup-{file}.elf", 7), qemu_sha256=observer.QEMU,
                image_sha256=file, setup_sha256=observer.SETUP[name], seconds=0.05, replies=replies)

    def log(self, **changes):
        records = {name: record | changes.get(name, {}) for name, record in self.records.items()}
        return "stage x\n" + "".join(f"run {name} {json.dumps(record)}\n" for name, record in records.items())

    def test_recorded_replies_give_the_same_traces(self):
        runs = observer.audit_log(self.log(), "qemu", self.images)
        self.assertEqual(runs, self.runs)
        text = observer.traces_source(runs)
        rows = re.search(r"Definition second_trace := \[\n(.+?)\]\.\n", text, re.S)[1]
        self.assertEqual(json.loads("[" + rows.replace(";", ",") + "]"), runs["high"]["trace"])
        self.assertIn("num-triggers=0", " ".join(self.records["high"]["argv"]))

    def test_altered_records(self):
        good = self.records["high"]
        swapped = [*good["replies"][1::-1], *good["replies"][2:]]
        launch = [part.replace(",num-triggers=0", "") for part in good["argv"]]
        for change, reason in (
            (dict(replies=good["replies"][:-1]), "recorded packet None"),
            (dict(replies=[*good["replies"], ["s", "T05"]]), "unexpected recorded packets"),
            (dict(replies=swapped), "expected qSupported"),
            (dict(argv=launch), "launch of high"),
            (dict(qemu_sha256="0" * 64), "files of high"), (dict(image_sha256="trip"), "files of high"),
            (dict(setup_sha256=observer.SETUP["linked"]), "files of high"), (dict(seconds=61), "time of high"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                observer.audit_log(self.log(high=change), "qemu", self.images)
        with self.assertRaisesRegex(ValueError, "one run of linked"):
            observer.audit_log(self.log().replace("run linked ", "ran linked "), "qemu", self.images)
        observer.audit_log(self.log(), "qemu", self.images)


if __name__ == "__main__":
    unittest.main()
