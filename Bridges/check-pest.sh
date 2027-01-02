#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake exe cache get`:
#   lake env bash Bridges/check-pest.sh /path/to/CancerLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
cancer=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=82aabce76846619ebc8591f57d1104b22817a56e
donor=CancerLib/Resistance/Containment
bridge=Bridges/PestContainment.lean
test "$(git -C "$cancer" rev-parse HEAD)" = "$donor_rev"
git -C "$cancer" diff --exit-code HEAD -- mathlib/CancerLib
cmp lean-toolchain "$cancer/mathlib/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/lib" "$out/src"
cp -r "$cancer/mathlib/CancerLib" "$out/src/"
export LEAN_PATH="$out/lib:$LEAN_PATH"
strict=(-DautoImplicit=false -DwarningAsError=true)
compile() { # source root, module path
  mkdir -p "$out/lib/$(dirname "$2")"
  lean -R "$1" "${strict[@]}" -o "$out/lib/$2.olean" "$1/$2.lean"
}
echo "AGRILIB=$(git rev-parse HEAD) BRIDGE=$(git hash-object $bridge)"
echo "CANCERLIB=$donor_rev DONOR=$(git -C "$cancer" hash-object "mathlib/$donor.lean")"
compile "$out/src" "$donor"
compile Bridges PestContainment
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum $bridge)
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$cancer/mathlib/$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -Ec "^theorem ([A-Za-z]+\.)?${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in treatedCourse_hold exists_treatedCourse_iff duration_le_holdTime holdTime_eq_add; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R Bridges "${strict[@]}" $bridge > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "(Unknown (identifier|constant)|Invalid field|does not contain) .*\b$name\b" "$out/without.log"
  done
  echo '== without an unrelated theorem, exists_longer_than_holding'
  rename exists_longer_than_holding
  compile Bridges PestContainment
  echo '== donor restored'
  cp "$cancer/mathlib/$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile Bridges PestContainment
  test "$(sha256sum $bridge)" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" $bridge > "$out/Edited.lean"
    if cmp -s $bridge "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem heldAtThreshold/,/:=$/s/ (hR : R₀ ≤ K)//'
  try '/^theorem season_iff/,/:= by/s/(hK : K < C) //'
  try '/^theorem season_iff/,/:= by/s|(r \* (1 - K / C)) := by|(r * (1 - K / (2 * C))) := by|'
  try '/^theorem holdTime_logistic/,/:= by/s/ (hL : L ≤ R₀)//'
  try '/^theorem killAll_le/,/:= by/s/N t = R t/N t ≤ K/'
  try '/^theorem heldBelow_time/,/:= by/s/L ≤ N t/N t ≤ L/'
  try '/^theorem season_120/,/:= by/s/1 120 R N/1 125 R N/'
  try '/^theorem season_120/,/:= by/s/S < 70/S < 69/'

  python3 -I - "$out" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path("Bridges/PestContainment.lean").read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:noncomputable )?(?:theorem|def|structure) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 10, (len(names), names)
names = ["AgriLib.PestContainment." + n for n in names]
names += ["CancerLib.Resistance." + n for n in ("treatedCourse_hold", "exists_treatedCourse_iff", "TreatedCourse.duration_le_holdTime", "holdTime_eq_add", "isLeast_duration")]
audit = folder / "PestAudit.lean"
audit.write_text("import PestContainment\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh PestContainment > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
