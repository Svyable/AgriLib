# SPDX-License-Identifier: 0BSD
"""Attach the complete replay to individual declarations without double counting."""
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile

from lean_inventory import uncomment

RECEIPT = "library-audit.json"
DIGEST = "library-audit.sha256"
CONFIG = {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "audit/library.py", "docs/lean_inventory.py", ".github/workflows/lean.yml"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode(data, expected):
    """Check the CI artifact before using any of its paths or names."""
    if sha(data) != expected:
        raise ValueError("Library verification record differs from the published CI digest")
    record = json.loads(data)
    assert record["schema"] == 1 and record["root"] == "AgriLibTest"
    assert re.fullmatch(r"[0-9a-f]{40}", record["proofCommit"])
    assert type(record["ciRun"]) is int and record["ciRun"] > 0
    pins = record["dependencySHA256"]
    assert CONFIG | {"AgriLib.lean", "AgriLibTest.lean"} <= pins.keys()
    for path, digest in pins.items():
        assert path in CONFIG or re.fullmatch(r"AgriLib(?:Test)?(?:/\w+)*\.lean", path), path
        assert re.fullmatch("[0-9a-f]{64}", digest)
    names = []
    for entry in record["entries"]:
        assert entry["file"] in pins and entry["file"].endswith(".lean")
        assert entry["kind"] in {"theorem", "lemma", "def"} and entry["line"] > 0
        assert set(entry["axioms"]) <= STANDARD, entry["name"]
        names.append(entry["name"])
    assert names and len(names) == len(set(names))
    code = "import AgriLibTest\n" + "".join(f"#print axioms {n}\n" for n in names)
    assert sha(code.encode()) == record["auditSHA256"]
    return record


def verify_history(root, record):
    """Rebuild the inventory at the audited revision using today's scanner."""
    sys.path.insert(0, str(root))
    from audit.library import roster
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d)
        for path, digest in record["dependencySHA256"].items():
            data = (subprocess.check_output(["git", "show", record["proofCommit"] + ":" + path], cwd=root)
                    if (root / ".git").exists() else (root / path).read_bytes())
            assert sha(data) == digest, path
            (dest / path).parent.mkdir(parents=True, exist_ok=True)
            (dest / path).write_bytes(data)
        assert (dest / "lean-toolchain").read_text().strip() == record["toolchain"]
        rows, pins = roster(dest)
        assert pins == record["dependencySHA256"]
        keys = ("name", "kind", "file", "line")
        assert [[r[k] for k in keys] for r in rows] == [[e[k] for k in keys] for e in record["entries"]]


def attach(root, entries, batches):
    path = root / "docs" / RECEIPT
    if not path.exists():
        return None
    digest = (path.parent / DIGEST).read_text().strip()
    record = decode(path.read_bytes(), digest)
    pins = record["dependencySHA256"]
    valid = {p for p, h in pins.items() if (root / p).is_file() and sha((root / p).read_bytes()) == h}

    @lru_cache(None)
    def unchanged(path):
        # Read imports only from identical source. A changed transitive donor
        # invalidates its clients while independent modules retain evidence.
        if path not in valid or not CONFIG <= valid:
            return False
        code = uncomment((root / path).read_text())
        imports = re.findall(r"^(?:public )?import (AgriLib[.\w]*)\s*$", code, re.M)
        return all(unchanged(mod.replace(".", "/") + ".lean") for mod in imports)

    by_name = {e["name"]: e for e in record["entries"]}
    matched = 0
    added = []
    for e in entries:
        old = by_name.get(e["name"])
        if not old or not all(old[k] == e[k] for k in ("file", "kind", "line")) or not unchanged(e["file"]):
            continue
        matched += 1
        e.update(axioms=old["axioms"], libraryReplay=True)
        if e["status"] != "source-only":
            continue  # Keep earlier evidence and its human-written description.
        e.update(sourceCommit=record["proofCommit"], proofCommit=record["proofCommit"],
                 ciRun=record["ciRun"], receiptPath=RECEIPT, receiptId="library",
                 status="kernel-checked-definition" if e["kind"] == "def" else "pinned-proof")
        if e["kind"] != "def":
            added.append(e)

    common = dict(proofCommit=record["proofCommit"], ciRun=record["ciRun"], toolchain=record["toolchain"],
                  receiptPath=RECEIPT, dependencyPinsMatch=len(valid) == len(pins))
    original = {e["name"] for batch, *_ in batches for e in batch["entries"]}
    total = sum(e["kind"] != "def" and e["name"] not in original for e in by_name.values())
    summary = dict(common, receiptId="library", namedAuditCount=len(by_name), auditCount=total,
                   matchedCount=len(added), sourceTheoremCount=sum(e["role"] == "source-theorem" for e in added),
                   regressionTheoremCount=sum(e["role"] == "regression-theorem" for e in added))
    return dict(common, sha256=digest, auditCount=len(by_name), matchedCount=matched), summary


DOMAINS = {
    "Soil and crop establishment": "SoilCrops SoilEstablishment LandMatching",
    "Yield and harvest": "Yield YieldResponse HarvestPlan",
    "Irrigation": "WaterDistribution WaterIrrigation WaterPlan WaterSupply WaterTariff Reservoir",
    "Grain and storage": "GrainCapacity GrainReserve SeasonsStorage ControlledRemoval RemovalValue SurplusSales",
    "Cooperation and logistics": "Sharing Cooperative Logistics LossyRouteInventory",
    "Crop reports": "DownsideReport ExpectedBudget OptimalReporting ReportBudget ReportCover ReportCredit ReportDual ReportSelection ReportSpread",
    "Risk and warnings": "Risk Warning AdaptiveStop BayesPrice Endpoint OddsExample OddsPrice RobustTail TailCertificate TailDuality TimeConsistency UniversalPrice",
    "Farm finance": "FarmFinance CreditLine",
    "Nutrition": "Nutrition NutritionData",
    "Production": "Production",
}
FAMILY = {module: domain for domain, group in DOMAINS.items() for module in group.split()}


def describe(root, entries, batches):
    """Add readable excerpts and related seed IDs independently of proof status."""
    tasks = root / "docs/tasks.json"
    seed = {t["declaration"]: t for t in json.loads(tasks.read_text())["tasks"]} if tasks.exists() else {}
    ids = {t["id"] for t in seed.values()}
    # Navigation hints only. Avoid ambiguous names and never promote evidence
    # from a lexical match. Lean's axiom audit is separate from this index.
    short = {}
    for e in entries:
        if e["kind"] == "def":
            short.setdefault(e["name"].split(".")[-1], []).append(e["name"])
    words = {key: seed[ns[0]]["id"] for key, ns in short.items() if len(ns) == 1 and ns[0] in seed}
    related = {}
    for batch, *_ in batches:
        for link in batch.get("relatedSeedTasks", []):
            for name in link["theoremEvidence"]:
                related.setdefault(name, set()).add(link["id"])

    @lru_cache(None)
    def source(path):
        raw = (root / path).read_text()
        return raw.splitlines(), uncomment(raw).splitlines()

    for e in entries:
        lines, clean = source(e["file"])
        start = e["line"] - 1
        end = start + 1
        while end < len(clean) and (not clean[end] or clean[end][0].isspace()):
            end += 1
        statement = "\n".join(clean[start:end]).rstrip()
        if e["kind"] != "def":
            statement = re.split(r"[ \t]+:=[ \t]*(?:by\b|$)", statement, 1, flags=re.M)[0]
        e["statementExcerpt"] = statement.strip()
        doc = ""
        prev = start - 1
        if prev >= 0 and lines[prev].rstrip().endswith("-/"):
            while prev > 0 and "/-" not in lines[prev]:
                prev -= 1
            if lines[prev].lstrip().startswith("/--"):
                doc = " ".join(" ".join(lines[prev:start]).strip()[3:-2].split())
        task = seed.get(e["name"])
        links = set(related.get(e["name"], []))
        if task:
            links.add(task["id"])
        links.update(re.findall(r"\bA\d{3}\b", doc))
        if e["kind"] != "def":
            hits = {words[w] for w in re.findall(r"[\w']+", statement) if w in words}
            e["seedMentions"] = sorted(hits)
            links.update(hits)
        e["seedIds"] = sorted(links & ids)
        if e.get("receiptId") == "library" or e["status"] == "source-only":
            module = Path(e["file"]).stem
            e["family"] = FAMILY.get(module, re.sub(r"(?<=[a-z])(?=[A-Z])", " ", module))
            e["summary"] = doc or (task and task["description"]) or " ".join(statement.split())
