#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Check the irrigation suite in a fresh environment at the checked-out revision."""
from pathlib import Path
import re
import subprocess
import tempfile

MODULES = ("WaterSupply", "WaterTariff", "WaterDistribution", "Reservoir", "WaterPlan", "WaterQuota")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    print("+", *args, flush=True)
    result = subprocess.run(args, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout


def verify():
    names, imports = [], []
    for name in MODULES:
        for root in ["AgriLib", "AgriLibTest"]:
            module = f"{root}.{name}"
            path = Path(root) / f"{name}.lean"
            imports.append(f"import {module}")
            run("lake", "env", "lean", "-DwarningAsError=true", str(path))
            run("lake", "env", "leanchecker", "-v", module)
            scope = []
            before = len(names)
            for line in path.read_text().splitlines():
                if line.startswith("namespace "):
                    scope.append(line.split()[1])
                elif line.startswith("end "):
                    assert scope.pop() == line.split()[1], path
                elif match := re.match(r"^theorem ([\w']+)", line):
                    names.append(".".join(scope + [match[1]]))
            assert not scope and len(names) > before, path
    # Replay all modules and dependencies from an empty kernel once. Do not
    # recheck the very same Mathlib closure separately for every leaf.
    group = Path("AgriLibTest/Irrigation.lean")
    assert group.read_text().splitlines()[3:] == ["public " + m for m in imports]
    run("lake", "env", "lean", "-DwarningAsError=true", str(group))
    run("lake", "env", "leanchecker", "--fresh", "-v", "AgriLibTest.Irrigation")
    assert len(names) == len(set(names))
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "WaterAudit.lean"
        audit.write_text("\n".join(imports + ["#print axioms " + n for n in names]) + "\n")
        log = run("lake", "env", "lean", "-DwarningAsError=true", str(audit), capture=True)
        print(log)
        for name in names:
            if f"'{name}' does not depend on any axioms" in log:
                continue
            match = re.search(re.escape(f"'{name}' depends on axioms: [") + r"([^\]]*)\]", log)
            assert match and {x.strip() for x in match[1].split(",")} <= ALLOWED, name
    print(f"Irrigation verified: {len(imports)} module replays + fresh closure, {len(names)} axiom checks", flush=True)


if __name__ == "__main__":
    verify()
