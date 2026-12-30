# SPDX-License-Identifier: 0BSD
"""Fail-closed controls for the full catalog audit."""
from library import read_axioms, roster, ROOT
from pathlib import Path
import shutil
import tempfile
import unittest


class AuditTests(unittest.TestCase):
    def test_complete(self):
        self.assertEqual(read_axioms("'x' does not depend on any axioms\n"
                                     "'y' depends on axioms: [propext, Quot.sound]\n",
                                     ["x", "y"]), {"x": [], "y": ["Quot.sound", "propext"]})

    def test_reject(self):
        one = "'x' depends on axioms: [propext]\n"
        for bad in ("", one * 2, "'x' depends on axioms: [sorryAx]", one.replace("x'", "y'")):
            with self.assertRaises(ValueError):
                read_axioms(bad, ["x"])

    def test_replay_scope(self):
        rows, paths = roster(ROOT)
        self.assertGreater(len(rows), 0)
        with tempfile.TemporaryDirectory() as tmp:
            for file in paths:
                target = Path(tmp) / file
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / file, target)
            self.assertEqual(roster(Path(tmp)), (rows, paths))
            missing = Path(tmp) / "AgriLib/New.lean"
            missing.write_text("theorem untracked : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "Outside fresh replay"):
                roster(Path(tmp))
            missing.unlink()
            source = Path(tmp) / "AgriLib.lean"
            source.write_text(source.read_text() + "\ntheorem fake : False := by sorry\n")
            with self.assertRaisesRegex(ValueError, "Uncertified construct"):
                roster(Path(tmp))


if __name__ == "__main__":
    unittest.main()
