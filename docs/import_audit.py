#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Refresh the public record from a completed AgriLib verification run."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from library_evidence import decode, verify_history, RECEIPT, DIGEST

ROOT = Path(__file__).resolve().parents[1]
REPO = "Svyable/AgriLib"


def inspect_run(run, log, data):
    if run["workflowName"] != "Lean verification" or run["conclusion"] != "success":
        raise ValueError("Use a successful Lean verification run")
    markers = re.findall(r"FULL AUDIT (\d+) declarations, fresh replay passed, SHA256 ([a-f0-9]{64})\b", log)
    if len(markers) != 1:
        raise ValueError("Expected one complete audit digest in the verification log")
    count, digest = markers[0]
    record = decode(data, digest)
    if record["ciRun"] != run["databaseId"] or record["proofCommit"] != run["headSha"]:
        raise ValueError("Artifact does not belong to this revision and run")
    if len(record["entries"]) != int(count):
        raise ValueError("Artifact and replay counts disagree")
    return record, digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=int)
    args = parser.parse_args()
    cmd = ["gh", "run", "view", str(args.run), "--repo", REPO]
    metadata = json.loads(subprocess.check_output(cmd + ["--json", "databaseId,headSha,workflowName,conclusion"]))
    if metadata["databaseId"] != args.run:
        raise ValueError("Unexpected workflow run")
    log = subprocess.check_output(cmd + ["--log"], text=True)
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["gh", "run", "download", str(args.run), "--repo", REPO,
                        "--name", "library-audit", "--dir", tmp], check=True)
        data = (Path(tmp) / RECEIPT).read_bytes()
    record, digest = inspect_run(metadata, log, data)
    verify_history(ROOT, record)
    (ROOT / "docs" / RECEIPT).write_bytes(data)
    (ROOT / "docs" / DIGEST).write_text(digest + "\n")
    print("Imported", len(record["entries"]), "declarations from", record["proofCommit"])


if __name__ == "__main__":
    main()
