"""False successes in simulated records and transcripts. No compiler or proof assistant."""

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k04_verify as verify


class Requirement(unittest.TestCase):
    def test_current_record(self):
        verify.check_requirement((verify.ROOT / "evidence/K0.4.md").read_bytes())

    def test_changed_or_missing_preamble(self):
        record = (verify.ROOT / "evidence/K0.4.md").read_bytes()
        for data in (b"!" + record[1:], record[len(verify.PREAMBLE):]):
            with self.assertRaisesRegex(ValueError, "changed K0.4 preamble"):
                verify.check_requirement(data)

    def test_changed_or_shifted_requirement(self):
        record = (verify.ROOT / "evidence/K0.4.md").read_bytes()
        start = len(verify.PREAMBLE)
        for data in (record[:start] + b"!" + record[start:], record[:start] + record[start+1:],
                     record[:start+8983] + b"!" + record[start+8984:]):
            with self.assertRaisesRegex(ValueError, "changed requirement"):
                verify.check_requirement(data)


class Records(unittest.TestCase):
    def test_finished_record(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp).resolve()
            (run / "output.log").write_bytes(b"output")
            argv, inputs = ["driver", "--move"], {"driver": ["abc", 420]}
            record = dict(step="K0.4", kind="mutation", argv=argv, inputs=inputs, state="finished",
                          exit_code=1, started=1, finished=2, python=sys.version, log_sha256=verify.sha(b"output"))

            def check(**changes):
                (run / "trial.json").write_text(json.dumps(record | changes))
                return verify.audit_record(run, "mutation", argv, inputs)

            self.assertEqual(check(), record)
            for change in (dict(step="K0.3"), dict(kind="proof"), dict(state="harness_error"),
                           dict(exit_code=0), dict(exit_code=True), dict(argv=["driver"]),
                           dict(log_sha256="wrong"), dict(inputs={"driver": ["abc", 384]}),
                           dict(finished=122)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    check(**change)


class Transcript(unittest.TestCase):
    def setUp(self):
        first = bytes(129)
        multi = bytes(136) + verify.D.to_bytes(8, "little")*2
        subject = bytes(136) + verify.T.to_bytes(8, "little")*2
        self.disk = dict(first=first, multi=multi, subject=subject)
        linked = verify.LINKED.copy()
        commands = []
        for name, step in (("first", "k03"), ("multi", "k04")):
            data = self.disk[name]
            linked[name+".elf"] = (len(data), verify.sha(data))
            size, pin = linked[name+".o"]
            commands += [
                f"command {name}-assemble zig -cc1as -triple riscv64-unknown-elf -target-cpu generic-rv64 "
                f"-target-feature -c -target-feature -relax -target-abi lp64 -filetype obj -o {name}.o {name}.s",
                f"stage {name}-assemble 0 0.100000",
                f"artifact {name}.o {size} {pin}",
                f"command {name}-link zig ld.lld -m elf64lriscv --threads=1 --no-relax --build-id=none "
                f"--fatal-warnings --strip-all -T ../../proof/{step}/{name}.ld -o {name}.elf {name}.o",
                f"stage {name}-link 0 0.100000",
                f"artifact {name}.elf {len(data)} {verify.sha(data)}"]
        binding = ""
        for name, data in self.disk.items():
            word = hex(int.from_bytes(data[128:], "little"))
            binding += f"def {name} : File := unpack {len(data)} [0x0, {word}]\n"
        binding += "def shifted : Bool := true\n"
        self.log = "\n".join([
            *commands, f"artifact subject.elf 152 {verify.sha(subject)}", "changes [137, 145]",
            *(f"disk {name} {data.hex()}" for name, data in self.disk.items()),
            "binding " + json.dumps(binding), f"artifact Checked.lean 4 {verify.sha(b'test')}",
            "command check lean -j1 -t0 -DwarningAsError=true Checked.lean",
            *verify.proof_output(self.disk, verify.expectations(True), True),
            "stage check 1 1.000000", "rejected K04.Fixtures.original_layout",
            'metrics {"seconds": 2.0, "self_maxrss": 50, "children_maxrss": 500, "output_bytes": 5000}', ""])
        self.linked = linked

    def audit(self, log):
        with patch.object(verify, "LINKED", self.linked), patch.object(verify, "checked_source", return_value=b"test"):
            return verify.audit_log(log, "lean", "zig", True)

    def test_moved_layout(self):
        probes = self.audit(self.log)["probes"]
        self.assertIn([0x80002000], probes["subject"][2])
        self.assertIn([0x80003000, 17, 6, 8192], probes["subject"][2])
        self.assertIn([0x80003001, 0, 6, 8193], probes["subject"][2])
        self.assertIn([0x8000300f, 0, 6, None], probes["subject"][2])
        self.assertIn([0x8000200f], probes["short"][2])
        self.assertIn([0x80001fff, 0, 5, None], probes["adjacent"][2])
        self.assertIsNone(probes["overlap"])

    def test_false_successes(self):
        for old, new in (
            ("-t0", "-t1"), ("--no-relax", "--relax"), ("artifact first.o 440", "artifact first.o 441"),
            ("changes [137, 145]", "changes []"), ("disk subject 00", "disk subject 01"),
            ("[0x0, 0x0]", "[0x1, 0x0]"), ("[0x0, 0x0]", "[0x0, 0x100]"),
            ("[0x0, 0x0]", "[0x0]"), ("shifted : Bool := true", "shifted : Bool := false"),
            ("transcription first 00", "transcription first 01"), ("Checked.lean 4", "Checked.lean 5"),
            ("accept_exact", "accept_stub"), ("Quot.sound", "sorryAx"), ("short_table", "short_header"),
            ("2147495937,0,6,8193", "2147495937,0,6,null"), ("probe overlap null", "probe overlap []"),
            ("table_end_exact", "table_one_short"), ("table_one_short", "short_table"),
            ("628:80:", "613:80:"), ("source := some 8192", "source := some 8193"),
            ("is false", "is false\nextra error:"), ("stage check 1", "stage check 0"),
            ("is false", "is true"), ("rejected K04.Fixtures.original_layout", ""),
            ('"seconds": 2.0', '"seconds": 121.0'), ('"self_maxrss": 50', '"self_maxrss": false'),
            ('"children_maxrss": 500', '"children_maxrss": 4294967297'), ('"output_bytes": 5000', '"output_bytes": 0')
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, self.log)
                with self.assertRaises(ValueError):
                    self.audit(self.log.replace(old, new, 1))


class CLI(unittest.TestCase):
    def setUp(self):
        self.files = dict(first=bytes(range(128)), multi=bytes(range(176)), moved=bytes(176))
        self.log = "\n".join(f"disk {key} {self.files[name].hex()}"
                             for key, name in (("first", "first"), ("multi", "multi"), ("subject", "moved")))
        self.files["table120"] = bytes(range(72)) + bytes(8) + bytes(range(80, 120))
        self.files["table119"] = self.files["table120"][:-1]
        self.files["overlap"] = bytes(range(104)) + b"\x01\x20" + bytes(6) + bytes(range(112, 176))
        self.files["missing"] = None

        probes = verify.expectations(True)
        b = 0x80000000
        cells = probes["first"][2]
        probes["table120"] = [b, [[5, 0, b, 4, 4, 4096]],
                              [[b+i, v, 5, i] for i, v in enumerate(b"\x7fELF")] + cells[4:]]
        d, t = 0x80002000, 0x80003000
        addresses = [d+1, *range(b, b+5), *range(t-1, t+17), *range(d-1, d+17), b]
        self.flags = [arg for a in addresses for arg in ("--address", hex(a))]
        self.replies = {}
        for name in ("first", "multi", "moved", "table120"):
            entry, segments, cells = probes["subject" if name == "moved" else name]
            by_address = {cell[0]: cell for cell in cells}
            queries = [by_address[a] for a in addresses]
            result = json.dumps([entry, segments, queries], separators=(",", ":"))
            self.replies[name] = (0, result.encode()+b"\n", b"")
        self.replies["table119"] = self.replies["overlap"] = (1, b"null\n", b"")
        self.replies["missing"] = (2, b"", b"K0.4 error: expected a regular file and natural addresses\n")

    def exercise(self, changes=None, rss=100):
        def command(argv, timeout, *, stdin, stdout, stderr):
            self.assertTrue(0 < timeout <= 120)
            self.assertEqual(argv[:6], ["python3", "-I", "-B", "tools/k04.py", "lean", "--extract"])
            self.assertEqual(argv[7:], self.flags)
            path = Path(argv[6])
            self.assertEqual(path.read_bytes() if path.exists() else None, self.files[path.stem])
            status, out, err = (changes or {}).get(path.stem, self.replies[path.stem])
            stdout.write(out)
            stderr.write(err)
            return status

        summary = {}
        with tempfile.TemporaryDirectory() as tmp, patch.object(verify, "run_command", command), \
                patch.object(verify.resource, "getrusage") as usage:
            usage.return_value.ru_maxrss = rss
            verify.run_cli("lean", self.log, Path(tmp), summary)
        return summary["cli"]["cases"]

    def test_all_cases(self):
        cases = self.exercise()
        self.assertEqual(list(cases), list(self.files))
        for name, row in cases.items():
            status, out, err = self.replies[name]
            self.assertEqual(row["exit_code"], status)
            self.assertEqual(row["stdout_sha256"], verify.sha(out))
            self.assertEqual(row["stderr_sha256"], verify.sha(err))

    def test_wrong_result_or_stream(self):
        multi = self.replies["multi"][1]
        entry, segments, cells = json.loads(multi)
        sorted_output = json.dumps([entry, segments, sorted(cells)], separators=(",", ":"))
        for name, status, out, err in (
            ("first", 1, self.replies["first"][1], b""),
            ("multi", 0, sorted_output.encode()+b"\n", b""),
            ("multi", 0, multi.replace(b",0,6,8193]", b",0,6,null]"), b""),
            ("moved", 0, multi, b""),
            ("table120", 0, self.replies["first"][1], b""),
            ("table119", 1, b"null", b""),
            ("overlap", 1, b"null\n", b"error\n"),
            ("missing", 2, b"", b"unrelated failure\n"),
            ("missing", 2, b"null\n", self.replies["missing"][2]),
        ):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "CLI mismatch: "+name):
                self.exercise({name: (status, out, err)})

    def test_missing_case_or_measurement(self):
        with patch.object(verify, "cli_cases", return_value=[]), self.assertRaisesRegex(ValueError, "incomplete"):
            self.exercise()
        for rss in (0, 2**32+1):
            with self.assertRaisesRegex(ValueError, "CLI limits"):
                self.exercise(rss=rss)


if __name__ == "__main__":
    unittest.main()
