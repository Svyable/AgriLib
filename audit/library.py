#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Audit every declaration displayed by the catalog, including examples."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "docs"))
from lean_inventory import inventory, uncomment

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "audit/library.py", "docs/lean_inventory.py", ".github/workflows/lean.yml")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def roster(root):
    files = sorted(p.relative_to(root).as_posix() for directory in ("AgriLib", "AgriLibTest")
                   for p in (root / directory).rglob("*.lean"))
    rows = [e for file in files for e in inventory(root, file)]
    names = [e["name"] for e in rows]
    if not rows or len(names) != len(set(names)):
        raise ValueError("Empty catalog or duplicate declaration")
    seen = set()

    def visit(file):
        if file in seen:
            return
        seen.add(file)
        code = uncomment((root / file).read_text())
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", code):
            raise ValueError(f"Uncertified construct in {file}")
        for mod in re.findall(r"^(?:public )?import (AgriLib[.\w]*)\s*$", code, re.M):
            visit(mod.replace(".", "/") + ".lean")

    visit("AgriLibTest.lean")
    missing = set(files + ["AgriLib.lean"]) - seen
    if missing:
        raise ValueError(f"Outside fresh replay: {sorted(missing)}")
    hashes = {file: digest(root / file) for file in sorted(seen.union(CONFIG))}
    return rows, hashes


def read_axioms(log, names):
    result = {}
    for m in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                         log, re.M):
        name, group = m.groups()
        axioms = sorted(x.strip() for x in (group or "").split(",") if x.strip())
        if name in result or not set(axioms) <= ALLOWED:
            raise ValueError(f"Duplicate or unapproved dependencies on {name}: {axioms}")
        result[name] = axioms
    if set(result) != set(names):
        raise ValueError(f"Unmatched axiom reports: {sorted(set(result) ^ set(names))}")
    return result


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd, check=True, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rows, hashes = roster(ROOT)
    head = run("git", "rev-parse", "HEAD", capture=True).strip()
    names = [e["name"] for e in rows]
    for module in ("SoilEstablishment", "YieldResponse", "HarvestPlan"):
        for tree in ("AgriLib", "AgriLibTest"):
            run("lake", "env", "lean", "-DwarningAsError=true", f"{tree}/{module}.lean")
            run("lake", "env", "leanchecker", "-v", f"{tree}.{module}")
    code = "import AgriLibTest\n" + "".join(f"#print axioms {n}\n" for n in names)
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "FullAudit.lean"
        source.write_text(code)
        log = run("lake", "env", "lean", "-DwarningAsError=true", str(source), capture=True)
    print(log, flush=True)
    axioms = read_axioms(log, names)
    run("lake", "env", "leanchecker", "--fresh", "-v", "AgriLibTest")
    result = {"schema": 1, "proofCommit": head, "ciRun": int(os.getenv("GITHUB_RUN_ID", "0")),
              "root": "AgriLibTest", "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
              "dependencySHA256": hashes, "auditSHA256": hashlib.sha256(code.encode()).hexdigest(),
              "entries": [{"name": e["name"], "kind": e["kind"], "file": e["file"], "line": e["line"],
                           "axioms": axioms[e["name"]]} for e in rows]}
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print("FULL AUDIT", len(rows), "declarations, fresh replay passed, SHA256", digest(args.output))


if __name__ == "__main__":
    main()
