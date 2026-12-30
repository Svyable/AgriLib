#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Inventory public Lean source; never infer kernel verification from syntax."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent

from lean_inventory import inventory
from library_evidence import attach, describe

def proof_receipts(root):
    """Load the historical receipt plus independent, source-bound overlays."""
    paths = [root / "docs/proof-receipts.json"]
    paths.extend(sorted((root / "docs/proof-receipts.d").glob("*.json")))
    result, seen_names, seen_ids = [], set(), set()
    for path in paths:
        receipt = json.loads(path.read_text())
        rid = receipt.get("receiptId", "starter-nutrition")
        assert receipt["schema"] == 1 and rid not in seen_ids, path
        assert len(receipt["entries"]) == receipt["auditCount"], path
        names = {e["name"] for e in receipt["entries"]}
        assert len(names) == len(receipt["entries"]) and not names & seen_names, path
        seen_names.update(names)
        seen_ids.add(rid)
        pins = receipt.get("dependencySHA256", {})
        if path != paths[0]:
            assert pins and all(not Path(p).is_absolute() and ".." not in Path(p).parts for p in pins), path
        pins_match = all((root / p).is_file() and hashlib.sha256((root / p).read_bytes()).hexdigest() == digest
                         for p, digest in pins.items())
        result.append((receipt, rid, path.relative_to(root / "docs").as_posix(), pins_match))
    return result

def generate(root, commit):
    proof_batches = proof_receipts(root)
    receipts = proof_batches[0][0]  # Preserve the historical single-receipt compatibility field.
    lookup = {e["name"]: (batch, rid, path, pins_match, e)
              for batch, rid, path, pins_match in proof_batches for e in batch["entries"]}
    definition_file = root / "docs/definition-receipts.json"
    definitions = json.loads(definition_file.read_text()) if definition_file.exists() else None
    definition_lookup = {r["name"]: r for r in definitions["entries"]} if definitions else {}
    pins_match = bool(definitions) and all(
        (root / p).is_file() and hashlib.sha256((root / p).read_bytes()).hexdigest() == digest
        for p, digest in definitions["dependencySHA256"].items())
    entries = []
    # Only explicitly public source trees; no external or private workspaces.
    paths = sorted(p for folder in ("AgriLib", "AgriLibTest")
                   for p in (root / folder).rglob("*.lean") if p.is_file())
    for path in paths:
        for entry in inventory(root, path.relative_to(root).as_posix()):
            match = lookup.get(entry["name"])
            if (match and match[3] and entry["kind"] in {"theorem", "lemma"}
                    and match[4]["file"] == entry["file"] and match[4]["line"] == entry["line"]
                    and match[4]["sourceSHA256"] == entry["sourceSHA256"]):
                batch, rid, path, _, receipt = match
                role = receipt.get("role", "regression-theorem" if entry["file"].startswith("AgriLibTest/")
                                   else "source-theorem")
                entry.update({"family": receipt["family"], "summary": receipt["summary"],
                              "status": "pinned-proof", "sourceCommit": batch["proofCommit"],
                              "proofCommit": batch["proofCommit"], "ciRun": batch["ciRun"],
                              "receiptId": rid, "receiptPath": path, "role": role})
            else:
                definition = definition_lookup.get(entry["name"])
                if (pins_match and definition and entry["kind"] == "def"
                        and definition["file"] == entry["file"]
                        and definition["sourceSHA256"] == entry["sourceSHA256"]):
                    entry.update({"family": definition["family"], "summary": definition["summary"],
                                  "status": "kernel-checked-definition",
                                  "sourceCommit": definitions["proofCommit"],
                                  "proofCommit": definitions["proofCommit"],
                                  "ciRun": definitions["ciRun"], "axioms": definition["axioms"]})
                    entries.append(entry)
                    continue
                entry.update({"family": "Regression" if entry["file"].startswith("AgriLibTest/") else ("Definition" if entry["kind"] == "def" else "Source inventory"),
                              "summary": "Discovered in source; no matching pinned verification receipt.",
                              "status": "source-only", "sourceCommit": commit})
            entries.append(entry)
    assert all(e.get("receiptId") in {r[1] for r in proof_batches}
               for e in entries if e["status"] == "pinned-proof")
    proof_summaries = []
    for batch, rid, path, matches in proof_batches:
        matched = [e for e in entries if e.get("receiptId") == rid and e["status"] == "pinned-proof"]
        proof_summaries.append({"receiptId": rid, "receiptPath": path,
            "proofCommit": batch["proofCommit"], "ciRun": batch["ciRun"],
            "auditCount": batch["auditCount"], "namedAuditCount": batch.get("namedAuditCount", batch["auditCount"]),
            "toolchain": batch["toolchain"], "dependencyPinsMatch": matches,
            "matchedCount": len(matched),
            "sourceTheoremCount": sum(e["role"] == "source-theorem" for e in matched),
            "regressionTheoremCount": sum(e["role"] == "regression-theorem" for e in matched)})
    for entry in entries:
        if "role" not in entry:
            entry["role"] = ("definition" if entry["kind"] == "def" else
                             "regression-theorem" if entry["file"].startswith("AgriLibTest/") else
                             "source-theorem")
    replay = attach(root, entries, proof_batches)
    if replay:
        proof_summaries.append(replay[1])
    describe(root, entries, proof_batches)
    return {"schema": 2, "inventoryCommit": commit, "libraryAudit": replay[0] if replay else None,
            "proofReceipts": proof_summaries,
            "proofReceipt": {"proofCommit": receipts["proofCommit"], "ciRun": receipts["ciRun"],
                             "auditCount": receipts["auditCount"], "toolchain": receipts["toolchain"]},
            "definitionReceipt": ({"proofCommit": definitions["proofCommit"], "ciRun": definitions["ciRun"],
                                   "ciJob": definitions["ciJob"], "auditCount": definitions["auditCount"],
                                   "toolchain": definitions["toolchain"], "dependencyPinsMatch": pins_match}
                                  if definitions else None),
            "entries": entries}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--commit", help="Exact source commit; normally resolved from git HEAD")
    args = parser.parse_args()
    commit = args.commit or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=args.root, text=True).strip()
    assert re.fullmatch(r"[0-9a-f]{40}", commit), "Expected full source commit SHA."
    data = generate(args.root, commit)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    matched = sum(e["status"] == "pinned-proof" for e in data["entries"])
    checked = sum(e["status"] == "kernel-checked-definition" for e in data["entries"])
    print(f"Inventory: {len(data['entries'])} declarations; {matched} matching pinned proofs; "
          f"{checked} checked definitions; {len(data['entries'])-matched-checked} source-only.")

if __name__ == "__main__":
    main()
