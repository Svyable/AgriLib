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

# Definition receipts are separate from the historical theorem receipt.
definition = json.loads((ROOT / "docs/definition-receipts.json").read_text())
assert definition["schema"] == 1 and re.fullmatch(r"[0-9a-f]{40}", definition["proofCommit"])
assert definition["auditCount"] == len(definition["entries"]) == 100
assert len({e["name"] for e in definition["entries"]}) == 100
def pinned_file(path):
    return (subprocess.check_output(["git", "show", f"{definition['proofCommit']}:{path}"], cwd=ROOT)
            if (ROOT / ".git").exists() else (ROOT / path).read_bytes())
for path, digest in definition["dependencySHA256"].items():
    assert hashlib.sha256(pinned_file(path)).hexdigest() == digest, path
expected_definitions = {}
for file in sorted({e["file"] for e in definition["entries"]}):
    data = pinned_file(file)
    text = data.decode()
    ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
    for m in re.finditer(r"^noncomputable def ([\w']+)\b", text, re.M):
        expected_definitions[ns + "." + m.group(1)] = (file, text[:m.start()].count("\n") + 1, hashlib.sha256(data).hexdigest())
assert expected_definitions == {e["name"]: (e["file"], e["line"], e["sourceSHA256"]) for e in definition["entries"]}
assert all(e["kind"] == "def" and set(e["axioms"]) <= {"propext","Classical.choice","Quot.sound"} for e in definition["entries"])
assert set(expected_definitions) == {t["declaration"] for t in json.loads((ROOT / "docs/tasks.json").read_text())["tasks"]}
print("Definition receipt matches 100 pinned source definitions, named axiom sets and dependency hashes; no follow-up theorem certified.")
