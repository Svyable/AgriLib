#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Validate all 100 seed tasks against real public Lean definitions; generate audit source."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent

def validate(root):
    payload = json.loads((root / "docs/tasks.json").read_text())
    assert payload["schemaVersion"] == 1 and payload["library"] == "AgriLib"
    tasks = payload["tasks"]
    ids = [t["id"] for t in tasks]
    assert ids == [f"A{i:03d}" for i in range(1, 101)], "Tasks must have 100 ordered unique IDs."
    assert len({t["declaration"] for t in tasks}) == 100
    assert len({t["family"] for t in tasks}) == 10
    assert all(sum(x["family"] == t["family"] for x in tasks) == 10 for t in tasks)
    modules = sorted({t["module"] for t in tasks})
    actual = set()
    for module in modules:
        source = root / (module.replace(".", "/") + ".lean")
        text = source.read_text()
        ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
        assert ns == module
        names = re.findall(r"^noncomputable def\s+([\w']+)\b", text, re.M)
        assert len(names) == 10, (module, names)
        actual.update(ns + "." + name for name in names)
    expected = {t["declaration"] for t in tasks}
    assert actual == expected, (actual - expected, expected - actual)
    for t in tasks:
        assert set(t) == {"id","family","title","declaration","module","description",
                          "statement","acceptance","dependencies","difficulty","status"}
        assert t["difficulty"] in {"starter","intermediate","advanced"} and t["status"] == "open"
        assert t["title"] and t["description"] and t["statement"] and len(t["acceptance"]) >= 3
        assert all(x in ids and x < t["id"] for x in t["dependencies"]), t["id"]
        assert t["declaration"].startswith(t["module"] + ".")
    print(f"Seed inventory: {len(actual)} real definitions, {len(tasks)} original seed tasks in {len(modules)} families (raw open status, not live availability).")
    return tasks, modules

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--audit-file", type=Path)
    parser.add_argument("--modules-file", type=Path)
    args = parser.parse_args()
    tasks, modules = validate(args.root)
    if args.audit_file:
        args.audit_file.write_text("\n".join("import " + m for m in modules) + "\n" +
            "\n".join("#print axioms " + t["declaration"] for t in tasks) + "\n")
    if args.modules_file:
        args.modules_file.write_text("\n".join(modules) + "\n")

if __name__ == "__main__":
    main()
