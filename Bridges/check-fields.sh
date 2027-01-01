#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build AgriLib.Production AgriLib.FarmFinance`:
#   lake env bash Bridges/check-fields.sh /path/to/EnergyLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
energy=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=a39ca4a73ca9b8eaa97ad9dd4adef1a1e736044f
donor=EnergyLib/Planning/PriceCertificate
bridge=Bridges/WholeFields.lean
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
compile "$out/src" EnergyLib/Foundations/Planning
compile "$out/src" "$donor"
compile Bridges WholeFields
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum $bridge)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$energy/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in share_le_priceBound exists_certificate; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" $bridge > "$out/without.log" 2>&1 || code=$?
    cat "$out/without.log"
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, unlocking_has_no_constant'
  rename unlocking_has_no_constant
  compile Bridges WholeFields
  echo '== donor restored'
  cp "$energy/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges WholeFields
  test "$(sha256sum $bridge)" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $bridge > "$out/Edited.lean"
    if cmp -s $bridge "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem exists_whole_plan/s/ (hintensity : ∀ r c, 0 ≤ intensity r c)//'
  try '/^theorem exists_whole_plan/,/:= by/s/ (hV : 0 < V)//'
  try '/^theorem exists_whole_plan/,/:= by/s/^    (hmargin : ∀ c, salePrice c - unitCost c ≤ V) :/    :/'
  try '/^theorem margin_le_shadowBound/,/:=$/s/ (hprice : ∀ r, 0 ≤ price r)//'
  try '/^theorem margin_le_shadowBound/,/:=$/s/(h : SplitPlan intensity capacity activity)/(h : productionFeasible intensity activity capacity)/'
  try '/^theorem four_fields/,/:= by/s/contributionMargin activity fieldSale fieldCost ≤ 25 := by/contributionMargin activity fieldSale fieldCost ≤ 24 := by/'
  try '/^theorem four_fields/,/:= by/s|fieldCost ≤ 51 / 2)|fieldCost ≤ 25)|'

  python3 -I - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/WholeFields.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 13, (len(names), names)
names = ["AgriLib.WholeFields." + n for n in names]
names += ["EnergyLib.PriceCertificate." + n for n in ("share_le_priceBound", "exists_certificate")]
audit = folder / "FieldsAudit.lean"
audit.write_text("import WholeFields\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh WholeFields > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
