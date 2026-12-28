#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check explicit catalog coverage, source hashes, and line anchors; not a proof verifier."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
CATALOG = json.loads((ROOT / "docs/proof-receipts.json").read_text())
entries = CATALOG["entries"]
assert CATALOG["schema"] == 1
assert re.fullmatch(r"[0-9a-f]{40}", CATALOG["proofCommit"])
assert CATALOG["auditCount"] == len(entries)
assert len({e["name"] for e in entries}) == len(entries)
expected = {}
for file in ["AgriLib/Nutrition.lean", "AgriLibTest/Nutrition.lean"]:
    if (ROOT / ".git").exists():
        # The receipt proves a pinned historical head. Do not silently relabel it as current.
        data = subprocess.check_output(["git", "show", f"{CATALOG['proofCommit']}:{file}"], cwd=ROOT)
    else:
        data = (ROOT / file).read_bytes()
    text = data.decode()
    ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
    digest = hashlib.sha256(data).hexdigest()
    for m in re.finditer(r"^theorem ([\w']+)\b", text, re.M):
        expected[ns + "." + m.group(1)] = (file, text[:m.start()].count("\n") + 1, digest)
actual = {e["name"]: (e["file"], e["line"], e["sourceSHA256"]) for e in entries}
assert actual == expected, "Catalog names, line anchors, or source hashes differ from the checked source."
assert all(e["family"] in {"Feasibility", "Procurement", "Regression"} and e["summary"] for e in entries)
print(f"Catalog source inventory matches all {len(actual)} declarations.")
