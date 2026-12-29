"""Which pins a tool folder from replay_setup.py replaces. No tool runs."""

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k03
from k03_pins import FILES, SWITCH, TREES
from replay_setup import BUILT


def pins(record):
    """Every path that k03.prepare identifies, with the digest it requires."""
    with (tempfile.TemporaryDirectory() as tmp, patch.object(k03, "identify") as identify,
          patch.object(k03.shutil, "copyfile")):
        cache = Path(tmp)
        if record is not None:
            (cache / "built.json").write_text(json.dumps(record))
        k03.prepare(cache, cache / SWITCH, cache / "model")
        return {str(call.args[0]).removeprefix(tmp): call.args[1] for call in identify.call_args_list}


class Pins(unittest.TestCase):
    def test_only_the_recorded_objects_and_python_differ(self):
        reference = pins(None)
        self.assertTrue(all(reference.values()))
        own = {(FILES | TREES)[path]: f"own {path.name}" for path in BUILT}
        changed = {path: pin for path, pin in pins(own).items() if pin != reference[path]}
        self.assertEqual(changed.pop(sys.executable), None)
        self.assertEqual(sorted(changed.values()), sorted(own.values()))
        self.assertEqual(pins({}), reference)


if __name__ == "__main__":
    unittest.main()
