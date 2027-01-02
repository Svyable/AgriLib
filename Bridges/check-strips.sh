#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Recovery.Decision`:
#   lake env bash /path/to/AgriLib/Bridges/check-strips.sh /path/to/AgriLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
agri=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=da0da8e9f5eab0dfd6660f662bc35aed4cc20be4
donor=WaveLib/Recovery/Decision
bridge=$agri/Bridges/StripTrial.lean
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
compile "$agri" AgriLib/Yield
compile "$agri/Bridges" StripTrial
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in exists_share_iff_recovers exists_whole_iff_recovers; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$agri/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, symmetry_needed'
  rename symmetry_needed
  compile "$agri/Bridges" StripTrial
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$agri/Bridges" StripTrial
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem not_separated/s/(d + 2)/(d + 1)/'
  try '/^theorem two_mul_le_of_recovers/,/:= by/s/2 \* ε ≤ C := by/3 * ε ≤ C := by/'
  try '/^theorem exists_recovers_iff_switches/,/:= by/s/ (hpos : Function.Injective pos)//'
  try '/^theorem exists_recovers_iff_switches/,/:= by/s/Switches pos A (d + 2) i := by/Switches pos A (d + 1) i := by/'
  try '/^theorem exists_recovers_iff_switches/,/:= by/s/Switches pos A (d + 2) i := by/Switches pos A (d + 3) i := by/'
  try '/^theorem exists_share_iff_switches/,/:= by/s/- c) ε p)/- c) (2 * ε) p)/'
  try '/^theorem exists_split_iff_switches/,/:= by/s/\[b + gain d x - c, b\] ≤ ε)/[b + gain d x - c, b] ≤ 2 * ε)/'
  try '/^theorem exists_whole_iff_switches/,/:= by/s/- c) (2 \* ε) p)/- c) ε p)/'
  try '/^theorem regret_eq_yield/,/:= by/s/!\[p, 1 - p\]/![p, p]/'
  try '/^theorem isLeast_two_blocks/,/:= by/s/(4 \* ε) := by/(2 * ε) := by/'
  try '/^theorem no_bound_side_by_side/,/:= by/s/{0} 1/{0} 0/'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|abbrev|inductive) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 31, (len(names), names)
names = ["AgriLib.StripTrial." + n for n in names]
names += ["WaveLib.Recovery." + n for n in ("exists_share_iff_recovers", "exists_whole_iff_recovers")]
audit = folder / "StripAudit.lean"
audit.write_text("import StripTrial\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh StripTrial > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
