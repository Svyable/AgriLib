#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check local anchors/assets and validate that the source catalog is reachable in the site."""
from html.parser import HTMLParser
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
class Site(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.refs = []
    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            assert attrs["id"] not in self.ids, attrs["id"]
            self.ids.add(attrs["id"])
        for attr in ("href", "src"):
            if attr in attrs:
                self.refs.append(attrs[attr])
site = Site()
site.feed((ROOT / "index.html").read_text())
for ref in site.refs:
    if ref.startswith("#"):
        assert ref[1:] in site.ids, ref
    elif not ref.startswith("https://") and ref not in ("./", "catalog.json"):
        assert (ROOT / ref).exists(), ref
assert {"theorem-search", "theorem-family", "catalog-results", "proof-receipt",
        "stock", "stock-value", "shortage", "cost", "verdict", "plot-point"} <= site.ids
assert (ROOT / "proof-receipts.json").exists()
assert (ROOT / "generate_catalog.py").exists()
assert (ROOT / "tasks/index.html").exists()
assert (ROOT / "tasks/tasks.js").exists()
assert (ROOT / "tasks.json").exists()
tasks_site = Site()
tasks_site.feed((ROOT / "tasks/index.html").read_text())
assert {"task-search","task-family","task-difficulty","task-clear","task-count","task-results","start-title"} <= tasks_site.ids
task_ids = {t['id'] for t in json.loads((ROOT / 'tasks.json').read_text())['tasks']}
for ref in tasks_site.refs:
    if ref.startswith("#"):
        assert ref[1:] in tasks_site.ids or ref[1:] in task_ids, ref
    elif not ref.startswith("https://") and "#" not in ref:
        assert (ROOT / "tasks" / ref).exists(), ref
print(f"Site anchors, assets, and controls passed: {len(site.ids)} unique IDs.")
