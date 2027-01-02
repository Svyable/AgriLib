#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Sampling.FaultyLinks`:
#   lake env bash /path/to/AgriLib/Bridges/check-lift.sh /path/to/AgriLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
agri=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=a317ae177348bb714ddcb95ff476f9047585fbc0
donor=WaveLib/Sampling/FaultyLinks
bridge=$agri/Bridges/SurveyedLift.lean
test "$(git rev-parse HEAD)" = "$donor_rev"
git diff --exit-code HEAD -- WaveLib lean-toolchain
cmp lean-toolchain "$agri/lean-toolchain"
python3 -I - "$agri/lake-manifest.json" "$(git -C .lake/packages/mathlib rev-parse HEAD)" <<'PY'
import json, sys
want = next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib")
assert want == sys.argv[2], (want, sys.argv[2])
print("MATHLIB=" + want)
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r .lake/build/lib/lean/WaveLib "$out/lib/"
cp -r WaveLib "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "AGRILIB=$(git -C "$agri" rev-parse HEAD) BRIDGE=$(git hash-object "$bridge")"
echo "WAVELIB=$donor_rev DONOR=$(git hash-object $donor.lean)"
compile "$agri" AgriLib/WaterIrrigation
compile "$agri/Bridges" SurveyedLift
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_recoversBlind_iff exists_recoversBlind_of_routes exists_recoversBlind_top_iff; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$agri/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, isLeast_blindError'
  rename isLeast_blindError
  compile "$agri/Bridges" SurveyedLift
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$agri/Bridges" SurveyedLift
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem exists_approval_iff/s/ (huv : u ≠ v)//'
  try '/^theorem exists_approval_iff/,/:= by/s|D (δ / 2) := by|D (δ / 3) := by|'
  try '/^theorem no_lift_from_loop/,/:= by/s/(fun _ => ε) 1 u v D C := by/(fun _ => ε) 0 u v D C := by/'
  try '/^theorem no_lift_from_loop/s/ (huv : u ≠ v)//'
  try '/^theorem exists_lift_of_three_routes/,/:= by/s/Fin 3 →/Fin 2 →/'
  try '/^theorem isLeast_energyError/,/:= by/s/ (hc : 0 < ρ \* g \* Q \/ e)//'
  try '/^theorem isLeast_energyError/,/:= by/s/(2 \* ε) e) := by/ε e) := by/'
  try '/^theorem exists_approval_of_all_pairs_iff/,/:= by/s/∧ 4 \* ε ≤ δ := by/∧ 2 * ε ≤ δ := by/'
  try '/^theorem four_stations/,/:= by/s/L δ A} 200 := by/L δ A} 100 := by/'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 8, (len(names), names)
names = ["AgriLib.SurveyedLift." + n for n in names]
names += ["WaveLib.Sampling." + n for n in (
    "exists_recoversBlind_iff", "exists_recoversBlind_of_routes", "exists_recoversBlind_top_iff")]
audit = folder / "LiftAudit.lean"
audit.write_text("import SurveyedLift\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh SurveyedLift > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
