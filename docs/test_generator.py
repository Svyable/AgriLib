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
assert all(e["status"] in {"pinned-proof", "source-only", "kernel-checked-definition"} for e in current["entries"])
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

# A changed definition or dependency pin must downgrade evidence conservatively.
definition = json.loads((root / "docs/definition-receipts.json").read_text())
with tempfile.TemporaryDirectory() as d:
    fixture = Path(d)
    (fixture / "docs").mkdir()
    for manifest in ("proof-receipts.json", "definition-receipts.json"):
        shutil.copy2(root / "docs" / manifest, fixture / "docs" / manifest)
    for file in sorted({e["file"] for e in definition["entries"]} | set(definition["dependencySHA256"])):
        target = fixture / file
        target.parent.mkdir(parents=True, exist_ok=True)
        data = subprocess.check_output(["git", "show", f"{definition['proofCommit']}:{file}"], cwd=root) if (root / ".git").exists() else (root / file).read_bytes()
        target.write_bytes(data)
    def checked():
        return {e["name"] for e in generate(fixture, sha)["entries"] if e["status"] == "kernel-checked-definition"}
    assert len(checked()) == 100
    altered = fixture / definition["entries"][0]["file"]
    altered.write_text(altered.read_text() + "\n-- changed definition source\n")
    assert len(checked()) == 90
    toolchain = fixture / "lean-toolchain"
    toolchain.write_text(toolchain.read_text() + "\n")
    assert len(checked()) == 0
print("Definition receipt regression passed: all 100 matched, changed source downgraded, changed dependency pins invalidate receipt.")

# Overlay evidence is independent: validate all bound bytes, exclude
# definitions and donors, retain unrelated receipts, and fail closed on a duplicate.
for manifest in sorted((root / "docs/proof-receipts.d").glob("*.json")):
    overlay = json.loads(manifest.read_text())
    with tempfile.TemporaryDirectory() as d:
        fixture = Path(d)
        (fixture / "docs/proof-receipts.d").mkdir(parents=True)
        shutil.copy2(root / "docs/proof-receipts.json", fixture / "docs/proof-receipts.json")
        shutil.copy2(manifest, fixture / "docs/proof-receipts.d" / manifest.name)
        for file in set(overlay["dependencySHA256"]) | {e["file"] for e in receipts["entries"]}:
            proof_commit = overlay["proofCommit"] if file in overlay["dependencySHA256"] else receipts["proofCommit"]
            data = subprocess.check_output(["git", "show", f"{proof_commit}:{file}"], cwd=root) if (root / ".git").exists() else (root / file).read_bytes()
            dest = fixture / file
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        def overlay_results():
            result = generate(fixture, sha)
            found = {e["name"]: e for e in result["entries"]}
            summary = next(b for b in result["proofReceipts"] if b["receiptId"] == overlay["receiptId"])
            return found, summary
        found, batch = overlay_results()
        declared = {e["name"] for e in overlay["entries"]}
        assert {e["name"] for e in found.values() if e.get("receiptId") == overlay["receiptId"]} == declared
        assert batch["matchedCount"] == overlay["auditCount"]
        assert batch["sourceTheoremCount"] == overlay["sourceTheoremCount"]
        assert batch["regressionTheoremCount"] == overlay["regressionTheoremCount"]
        assert all(found[e["name"]]["kind"] == "theorem" and found[e["name"]]["ciRun"] == overlay["ciRun"]
                   and found[e["name"]]["sourceCommit"] == overlay["proofCommit"] for e in overlay["entries"])
        assert all(found[e["name"]]["status"] == "pinned-proof" for e in receipts["entries"])
        for probe in (overlay["entries"][0]["file"], overlay["entries"][-1]["file"], "lake-manifest.json", overlay["auditFile"]):
            file = fixture / probe
            original = file.read_bytes()
            file.write_bytes(original + b"\n")
            found, batch = overlay_results()
            assert batch["matchedCount"] == 0 and not batch["dependencyPinsMatch"]
            assert all(found[n]["status"] == "source-only" for n in declared)
            assert all(found[e["name"]]["status"] == "pinned-proof" for e in receipts["entries"])
            file.write_bytes(original)
        if overlay.get("auditMode") == "irrigation-closure-v1":
            for path in ["AgriLib/WaterIrrigation.lean", "AgriLibTest/Irrigation.lean"]:
                probe = fixture / path
                original = probe.read_bytes()
                probe.write_bytes(original + b"\n-- changed input\n")
                assert overlay_results()[1]["matchedCount"] == 0
                probe.write_bytes(original)
            assert overlay_results()[1]["matchedCount"] == overlay["auditCount"]
        # Explicit donor-file pin regression, not only manifest/source changes.
        donor = fixture / "AgriLib/GrainReserve.lean"
        if donor.exists() and "AgriLib/GrainReserve.lean" in overlay["dependencySHA256"]:
            original = donor.read_bytes()
            donor.write_bytes(original + b"\n-- stale donor\n")
            assert overlay_results()[1]["matchedCount"] == 0
            donor.write_bytes(original)
        duplicate = fixture / "docs/proof-receipts.d/duplicate.json"
        dup = dict(overlay)
        dup["receiptId"] = "duplicate"
        duplicate.write_text(json.dumps(dup))
        try:
            generate(fixture, sha)
        except AssertionError:
            pass
        else:
            raise AssertionError("Duplicate proof names must not be double-counted.")
        duplicate.unlink()
        assert overlay_results()[1]["matchedCount"] == overlay["auditCount"]
    print(f"Overlay regression {overlay['receiptId']}: exact source/test and role counts; stale source, test, dependency and audit downgrade; duplicate names rejected; prior receipt preserved.")

from library_evidence import RECEIPT, DIGEST, decode, sha as fingerprint
artifact = root / "docs" / RECEIPT
digest = (root / "docs" / DIGEST).read_text().strip()
record = decode(artifact.read_bytes(), digest)
with tempfile.TemporaryDirectory() as d:
    fixture = Path(d)
    (fixture / "docs").mkdir()
    for manifest in ("proof-receipts.json", "tasks.json", RECEIPT, DIGEST):
        shutil.copy2(root / "docs" / manifest, fixture / "docs" / manifest)
    for path in record["dependencySHA256"]:
        file = fixture / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(subprocess.check_output(["git", "show", record["proofCommit"] + ":" + path], cwd=root)
                         if (root / ".git").exists() else (root / path).read_bytes())

    def scanned():
        return {e["name"]: e for e in generate(fixture, sha)["entries"]}

    original = scanned()
    assert len(original) == len(record["entries"])
    assert all(e.get("libraryReplay") and e["status"] != "source-only" for e in original.values())
    harvest = "AgriLib.Yield.marketable_target_iff"
    stand = "AgriLib.SoilCrops.robust_stand_iff"
    assert original[harvest]["seedIds"] == ["A061", "A062", "A065"]
    assert "y < p" in original[harvest]["statementExcerpt"]
    assert original[stand]["seedIds"] == ["A007", "A008"]
    assert "A013" in original["AgriLib.SeasonsStorage.stockAfterFlow_conservation"]["seedMentions"]
    assert "A053" in original["AgriLib.Risk.pooled_le_downside"]["seedIds"]
    for path in ("AgriLib/Yield.lean", "AgriLib/YieldResponse.lean", "AgriLib/HarvestPlan.lean"):
        file = fixture / path
        data = file.read_bytes()
        file.write_bytes(data + b"\n")
        changed = scanned()
        assert changed[harvest]["status"] == "source-only" and "axioms" not in changed[harvest]
        assert changed["AgriLibTest.HarvestPlan.desk_threshold"]["status"] == "source-only"
        assert changed[stand]["status"] == "pinned-proof"
        file.write_bytes(data)
    for path in ("lean-toolchain", "lake-manifest.json", "audit/library.py", "docs/lean_inventory.py"):
        file = fixture / path
        data = file.read_bytes()
        file.write_bytes(data + b"\n")
        assert not any(e.get("libraryReplay") for e in scanned().values())
        file.write_bytes(data)
    assert scanned() == original
    changed = json.loads(artifact.read_bytes())
    changed["entries"][0]["axioms"].append("unapproved")
    corrupted = json.dumps(changed).encode()
    for check in (digest, fingerprint(corrupted)):
        try:
            decode(corrupted, check)
        except (ValueError, AssertionError):
            pass
        else:
            raise AssertionError("Accepted altered evidence")
print("Library audit regression passed for transitive changes, independent modules and tampering.")

from import_audit import inspect_run
meta = dict(workflowName="Lean verification", conclusion="success", databaseId=record["ciRun"],
            headSha=record["proofCommit"])
message = f"FULL AUDIT {len(record['entries'])} declarations, fresh replay passed, SHA256 {digest}"
assert inspect_run(meta, message, artifact.read_bytes()) == (record, digest)
for patch, log in [({"conclusion":"failure"}, message), ({"headSha":"0"*40}, message),
                   ({"databaseId":0}, message), ({"workflowName":"Docs"}, message),
                   ({}, message + "\n" + message), ({}, ""), ({}, message.replace(digest, "0"*64))]:
    try:
        inspect_run({**meta, **patch}, log, artifact.read_bytes())
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted mismatched CI evidence")
print("Audit import checks require a successful run, exact head and a unique matching log digest.")
