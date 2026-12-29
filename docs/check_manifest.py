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

# Additional theorem receipts are independent of the original nutrition batch.
# Verify historical proof bytes and audit membership, not today's compilation.
seen = {e["name"] for e in entries}
task_map = {t["id"]: t for t in json.loads((ROOT / "docs/tasks.json").read_text())["tasks"]}
for manifest in sorted((ROOT / "docs/proof-receipts.d").glob("*.json")):
    overlay = json.loads(manifest.read_text())
    assert overlay["schema"] == 1 and re.fullmatch(r"[0-9a-f]{40}", overlay["proofCommit"])
    assert overlay["receiptId"] == manifest.stem
    assert all(isinstance(overlay[k], int) and overlay[k] > 0 for k in ("ciRun", "ciJob"))
    proof_entries = overlay["entries"]
    assert overlay["auditCount"] == len(proof_entries)
    names = {e["name"] for e in proof_entries}
    assert len(names) == len(proof_entries) and not names & seen, manifest
    seen.update(names)
    assert overlay["sourceTheoremCount"] == sum(e["role"] == "source-theorem" for e in proof_entries)
    assert overlay["regressionTheoremCount"] == sum(e["role"] == "regression-theorem" for e in proof_entries)
    assert overlay["auditCount"] == overlay["sourceTheoremCount"] + overlay["regressionTheoremCount"]
    assert overlay["namedAuditCount"] == overlay["auditCount"] + overlay["namedDefinitionCount"] + overlay["nativeDonorAuditCount"]
    assert overlay["independentFreshReplays"] == 2

    def overlay_file(path):
        assert not Path(path).is_absolute() and ".." not in Path(path).parts, path
        return (subprocess.check_output(["git", "show", f"{overlay['proofCommit']}:{path}"], cwd=ROOT)
                if (ROOT / ".git").exists() else (ROOT / path).read_bytes())

    pins = overlay["dependencySHA256"]
    assert {"lean-toolchain", "lakefile.toml", "lake-manifest.json", overlay["auditFile"]} <= set(pins)
    for path, digest in pins.items():
        assert re.fullmatch(r"[0-9a-f]{64}", digest) and hashlib.sha256(overlay_file(path)).hexdigest() == digest, path
    expected_overlay = {}
    for file in sorted({e["file"] for e in proof_entries}):
        assert file in pins, file
        assert file.startswith(("AgriLib/", "AgriLibTest/")) and file.endswith(".lean")
        data = overlay_file(file)
        text = data.decode()
        ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
        role = "regression-theorem" if file.startswith("AgriLibTest/") else "source-theorem"
        for m in re.finditer(r"^theorem ([\w']+)\b", text, re.M):
            expected_overlay[ns + "." + m.group(1)] = (file, text[:m.start()].count("\n") + 1, pins[file], role)
    assert {e["name"]: (e["file"], e["line"], e["sourceSHA256"], e["role"]) for e in proof_entries} == expected_overlay
    assert all(e["kind"] == "theorem" and e["summary"] and e["family"]
               and set(e["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for e in proof_entries)
    audited = re.findall(r"^#print axioms (\S+)", overlay_file(overlay["auditFile"]).decode(), re.M)
    assert len(audited) == len(set(audited)) == overlay["namedAuditCount"] and names <= set(audited)
    for link in overlay.get("relatedSeedTasks", []):
        assert task_map[link["id"]]["declaration"] == link["declaration"]
        assert set(link["theoremEvidence"]) <= names and link["note"]
    print(f"Overlay {overlay['receiptId']}: {len(names)} pinned theorem entries ({overlay['sourceTheoremCount']} source, "
          f"{overlay['regressionTheoremCount']} regression), {len(audited)} audit names; raw seed status unchanged.")
