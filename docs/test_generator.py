#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check new source discovery and conservative stale-receipt behavior."""
from pathlib import Path
import shutil
import tempfile
import json
import subprocess
from generate_catalog import generate

root = Path(__file__).resolve().parent.parent
sha = "1234567890123456789012345678901234567890"
current = generate(root, sha)
assert all(e["status"] in {"pinned-proof", "source-only"} for e in current["entries"])
receipts = json.loads((root / "docs/proof-receipts.json").read_text())
with tempfile.TemporaryDirectory() as d:
    fixture = Path(d)
    # Build fixtures from the receipt's pinned source, not today's potentially changed files.
    for file in sorted({e["file"] for e in receipts["entries"]}):
        (fixture / file).parent.mkdir(parents=True, exist_ok=True)
        if (root / ".git").exists():
            data = subprocess.check_output(["git", "show", f"{receipts['proofCommit']}:{file}"], cwd=root)
        else:
            data = (root / file).read_bytes()
        (fixture / file).write_bytes(data)
    (fixture / "docs").mkdir()
    shutil.copy2(root / "docs/proof-receipts.json", fixture / "docs/proof-receipts.json")
    path = fixture / "AgriLib/Nutrition.lean"
    path.write_text(path.read_text() + "\n-- changed source without a new verification receipt\n")
    (fixture / "AgriLib/New.lean").write_text(
        "/-\ntheorem comment_not_real : False := sorry\n-/\n"
        "namespace AgriLib.Fresh\nsection Test\n"
        "theorem new_source : True := trivial\n"
        "private theorem private_helper : True := trivial\n"
        "end Test\nend AgriLib.Fresh\n")
    tested = {e["name"]: e for e in generate(fixture, sha)["entries"]}
    assert tested["AgriLib.Fresh.new_source"]["status"] == "source-only"
    assert "AgriLib.Fresh.private_helper" not in tested
    assert "comment_not_real" not in " ".join(tested)
    assert tested["AgriLib.Nutrition.feasible_iff_fullStock"]["status"] == "source-only"
    assert tested["AgriLibTest.Nutrition.sharp"]["status"] == "pinned-proof"
print("Generator regression passed: new declaration discovered, stale receipt downgraded, unchanged proof retained.")
