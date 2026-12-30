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
    generated = overlay.get("auditMode") == "irrigation-closure-v1"
    if generated:
        assert overlay["auditFile"] == "audit/check_water.py"
        assert overlay["independentFreshReplays"] == 1
        assert overlay["namedAuditCount"] == overlay["auditCount"]
    else:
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
        role = "regression-theorem" if file.startswith("AgriLibTest/") else "source-theorem"
        # Reservoir has nested namespaces. Keep the fully qualified name.
        scope = []
        for number, line in enumerate(text.splitlines(), 1):
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end ") and scope and line.split()[1] == scope[-1]:
                scope.pop()
            elif match := re.match(r"^theorem ([\w']+)", line):
                full = ".".join(scope + [match[1]])
                assert full not in expected_overlay, full
                expected_overlay[full] = (file, number, pins[file], role)
    assert {e["name"]: (e["file"], e["line"], e["sourceSHA256"], e["role"]) for e in proof_entries} == expected_overlay
    assert all(e["kind"] == "theorem" and e["summary"] and e["family"]
               and set(e["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for e in proof_entries)
    audit = overlay_file(overlay["auditFile"]).decode()
    if generated:
        # Reconstruct the generated audit without executing historical project code.
        import ast
        declared = ast.literal_eval(re.search(r"^MODULES = (.+)$", audit, re.M).group(1))
        modules = [f"{r}.{m}" for m in declared for r in ("AgriLib", "AgriLibTest")]
        files = [m.replace(".", "/") + ".lean" for m in modules]
        assert set(files) == {e["file"] for e in proof_entries}
        assert {"AgriLib/WaterIrrigation.lean", "AgriLibTest/Irrigation.lean"} <= set(pins)
        root_imports = overlay_file("AgriLibTest/Irrigation.lean").decode().splitlines()[3:]
        assert root_imports == ["public import " + m for m in modules]
        assert overlay["independentModuleReplays"] == len(modules)
        assert 'run("lake", "env", "leanchecker", "-v", module)' in audit
        assert 'run("lake", "env", "leanchecker", "--fresh", "-v", "AgriLibTest.Irrigation")' in audit
        ordered = [n for file in files for n, data in expected_overlay.items() if data[0] == file]
        commands = ["import " + m for m in modules] + ["#print axioms " + n for n in ordered]
        audit = "\n".join(commands) + "\n"
        assert hashlib.sha256(audit.encode()).hexdigest() == overlay["generatedAuditSHA256"]
        assert [e["name"] for e in proof_entries] == ordered
    audited = re.findall(r"^#print axioms (\S+)", audit, re.M)
    assert len(audited) == len(set(audited)) == overlay["namedAuditCount"] and names <= set(audited)
    for link in overlay.get("relatedSeedTasks", []):
        assert task_map[link["id"]]["declaration"] == link["declaration"]
        assert set(link["theoremEvidence"]) <= names and link["note"]
    print(f"Overlay {overlay['receiptId']}: {len(names)} pinned theorem entries ({overlay['sourceTheoremCount']} source, "
          f"{overlay['regressionTheoremCount']} regression), {len(audited)} audit names; raw seed status unchanged.")

# The artifact is intentionally kept byte-for-byte as uploaded by Lean verification.
from library_evidence import RECEIPT, DIGEST, decode, verify_history
record = decode((ROOT / "docs" / RECEIPT).read_bytes(), (ROOT / "docs" / DIGEST).read_text().strip())
verify_history(ROOT, record)
print("Whole-library replay matches historical source, configuration and audit for",
      len(record["entries"]), "declarations at", record["proofCommit"])
