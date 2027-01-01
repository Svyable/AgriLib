#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Create one immutable-revision site artifact, with cache-busted asset names."""
from pathlib import Path
import argparse
import json
import re
import shutil
from generate_catalog import generate

ROOT = Path(__file__).resolve().parent.parent

def package(root, output, commit):
    assert re.fullmatch(r"[0-9a-f]{40}", commit), "Expected full source SHA."
    site = root / "docs"
    output.mkdir(parents=True, exist_ok=True)
    version = commit[:12]
    stylesheet = f"style-{version}.css"
    script = f"app-{version}.js"
    catalog = f"catalog-{version}.json"
    mark = f"mark-{version}.svg"
    for source, destination in (
        ("style.css", stylesheet), ("app.js", script),
        ("share-card-v1.png", "share-card-v1.png"),
        ("reservoir.html", "reservoir.html"), ("yield.html", "yield.html"),
        ("seed.html", "seed.html"),
        ("library-audit.json", "library-audit.json"), ("library-audit.sha256", "library-audit.sha256"),
        ("report-budget.html", "report-budget.html"),
        (".nojekyll", ".nojekyll"), ("proof-receipts.json", "proof-receipts.json"),
        ("definition-receipts.json", "definition-receipts.json"), ("mark.svg", mark), ("mark.svg", "mark.svg")
    ):
        shutil.copyfile(site / source, output / destination)
    # Carry raw independent receipts into the public artifact, not just their generated summary.
    for manifest in sorted((site / "proof-receipts.d").glob("*.json")):
        target = output / "proof-receipts.d" / manifest.name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(manifest, target)
        assert target.read_bytes() == manifest.read_bytes()
    data = generate(root, commit)
    for batch in data["proofReceipts"]:
        assert (output / batch["receiptPath"]).is_file(), batch["receiptPath"]
    encoded = json.dumps(data, indent=2) + "\n"
    (output / catalog).write_text(encoded)
    # Stable, machine-readable catalog endpoint; the interactive page uses the versioned alias.
    (output / "catalog.json").write_text(encoded)
    tasks = f"tasks-{version}.json"
    shutil.copyfile(site / "tasks.json", output / tasks)
    shutil.copyfile(site / "tasks.json", output / "tasks.json")
    (output / "tasks").mkdir(exist_ok=True)
    tasks_script = f"tasks-{version}.js"
    shutil.copyfile(site / "tasks/tasks.js", output / "tasks" / tasks_script)
    tasks_html = (site / "tasks/index.html").read_text()
    tasks_html = tasks_html.replace('href="../style.css"', f'href="../{stylesheet}"').replace('../mark.svg', f'../{mark}')
    tasks_html = tasks_html.replace('src="tasks.js" defer',
        f'src="{tasks_script}" data-tasks="../{tasks}" data-catalog="../{catalog}" defer')
    (output / "tasks/index.html").write_text(tasks_html)
    html = (site / "index.html").read_text()
    assert 'href="style.css"' in html and 'src="app.js" defer' in html
    html = html.replace('href="style.css"', f'href="{stylesheet}"').replace('mark.svg', mark)
    html = html.replace('src="app.js" defer', f'src="{script}" data-catalog="{catalog}" defer')
    html = html.replace('href="catalog.json"', f'href="{catalog}"')
    (output / "index.html").write_text(html)
    assert all((output / file).exists() for file in [stylesheet, script, catalog, mark, "index.html"])
    assert f'data-catalog="{catalog}"' in html and f'href="{stylesheet}"' in html
    matched = sum(e["status"] == "pinned-proof" for e in data["entries"])
    checked = sum(e["status"] == "kernel-checked-definition" for e in data["entries"])
    print(f"Versioned asset package {version}: {len(data['entries'])} declarations; "
          f"{matched} matching pinned proofs; {checked} checked definitions; {len(data['entries'])-matched-checked} source-only.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args()
    package(ROOT, args.output, args.commit)
