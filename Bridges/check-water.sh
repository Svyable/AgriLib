#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build AgriLib.YieldResponse`:
#   lake env bash Bridges/check-water.sh /path/to/EnergyLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
energy=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=7fc3d0cda466ab8cffbd8e2299fdfe2130075f95
donor=EnergyLib/Planning/FairShares
bridge=Bridges/FairWater.lean
test "$(git -C "$energy" rev-parse HEAD)" = "$donor_rev"
git -C "$energy" diff --exit-code HEAD -- EnergyLib
cmp lean-toolchain "$energy/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$energy/EnergyLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "AGRILIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object $bridge)"
echo "ENERGYLIB=$donor_rev DONOR=$(git -C "$energy" hash-object "$donor.lean")"
compile "$out/src" "$donor"
compile Bridges FairWater
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum $bridge)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$energy/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -Ec "^theorem ([A-Za-z]+\.)?${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_isProportionallyFair best_le total_ge single_mem_deliverable; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" $bridge > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "(Unknown (identifier|constant)|Invalid field|does not contain) .*\b$name\b" "$out/without.log"
  done
  echo '== without an unrelated theorem, no_guarantee_without_convexity'
  rename no_guarantee_without_convexity
  compile Bridges FairWater
  echo '== donor restored'
  cp "$energy/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges FairWater
  test "$(sha256sum $bridge)" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $bridge > "$out/Edited.lean"
    if cmp -s $bridge "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem exists_fair_delivery/,/:= by/s/ (halone : ∀ l j, a l j \* demand j ≤ F l)//'
  try '/^theorem exists_fair_delivery/,/:= by/s/(hL : ∀ j, yield j (demand j) ≤ L) //'
  try '/^theorem exists_fair_delivery/,/:= by/s|/ L) - 1) /|/ L) - 1 / 2) /|'
  try '/^theorem exists_fair_delivery/,/:= by/s|(∀ j, yield j (demand j) / Fintype.card ι ≤|(∀ j, yield j (demand j) ≤|'
  try '/^structure WaterResponse/,/^$/{/concave :/d}'
  try '/^structure WaterResponse/,/^$/{/le_full :/d}'
  try '/^theorem four_equal_farms/,/:= by/s|3 / 4 \*|4 / 5 *|'
  try '/^theorem waterResponse_limitingFactor/,/:= by/s| / s) := by| / (2 * s)) := by|'
  try '/^theorem three_quarters_attained/,/:= by/s|= 3 / 2 ∧|= 8 / 5 ∧|'
  try '/^theorem no_fair_delivery_with_startup/,/:= by/s/2 \* w - 1/2 * w/'

  python3 -I - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/FairWater.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|structure) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 14, (len(names), names)
names = ["AgriLib.FairWater." + n for n in names]
names += ["EnergyLib.FairShares." + n for n in ("exists_isProportionallyFair", "IsProportionallyFair.best_le", "IsProportionallyFair.total_ge", "single_mem_deliverable")]
audit = folder / "WaterAudit.lean"
audit.write_text("import FairWater\n" + "".join(f"#print axioms {n}\n" for n in names))
log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)], text=True)
print(log)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert {n for n, _ in rows} == set(names)
for n, a in rows:
    assert set(filter(None, map(str.strip, a.split(",")))) <= {"propext", "Classical.choice", "Quot.sound"}, (n, a)
print("Checked", len(names), "declarations")
PY
fi

if [ "$part" != controls ]; then
  echo 'Replaying the bridge and all its imports from scratch'
  leanchecker --verbose --fresh FairWater > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
