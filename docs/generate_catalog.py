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

def uncomment(text):
    """Remove Lean nested block/line comments while preserving source line numbers."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            out.extend("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.extend(" " * (j-i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

def inventory(root, file):
    data = (root / file).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    scope = []
    for n, raw in enumerate(uncomment(data.decode()).splitlines(), 1):
        line = raw.strip()
        ns = re.match(r"^namespace\s+(\S+)", line)
        section = re.match(r"^(?:noncomputable\s+)?section(?:\s+(\S+))?$", line)
        if ns:
            scope.append(("namespace", ns.group(1)))
        elif section:
            scope.append(("section", section.group(1) or ""))
        elif re.match(r"^end(?:\s|$)", line):
            if scope:
                scope.pop()
        else:
            decl = re.match(r"^(?:@\[[^\]]+\]\s*)?(?:(?:public|protected|noncomputable)\s+)*"
                            r"(theorem|lemma|def)\s+([^\s({:\[]+)", line)
            if not decl:
                continue
            kind, short = decl.groups()
            prefix = ".".join(name for kind_, name in scope if kind_ == "namespace")
            name = prefix + "." + short if prefix else short
            yield {"name": name, "kind": kind, "file": file, "line": n,
                   "sourceSHA256": digest, "statementExcerpt": line[:200]}

def generate(root, commit):
    receipts = json.loads((root / "docs/proof-receipts.json").read_text())
    lookup = {r["name"]: r for r in receipts["entries"]}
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
            receipt = lookup.get(entry["name"])
            if receipt and receipt["file"] == entry["file"] and receipt["sourceSHA256"] == entry["sourceSHA256"]:
                entry.update({"family": receipt["family"], "summary": receipt["summary"],
                              "status": "pinned-proof", "sourceCommit": receipts["proofCommit"],
                              "proofCommit": receipts["proofCommit"], "ciRun": receipts["ciRun"]})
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
    return {"schema": 2, "inventoryCommit": commit,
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
