#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the root of a WaveLib checkout, after `lake build +WaveLib.Recovery.SensorSpacing`:
#   lake env bash /path/to/AgriLib/Bridges/check-probes.sh /path/to/AgriLib [controls|fresh-replay]
# Without a second argument both parts run.
set -euo pipefail
agri=$(realpath "$1")
part=${2:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
donor_rev=909ba8638bcc6b0a93e657b04f83748385a45f5a
donor=WaveLib/Recovery/SensorSpacing
bridge=$agri/Bridges/FieldProbes.lean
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
compile "$agri" AgriLib/SoilCrops
compile "$agri/Bridges" FieldProbes
echo 'The bridge compiles against the unchanged donor'

if [ "$part" != fresh-replay ]; then
  before=$(sha256sum "$bridge")
  rename() {
    sed -E "s/\b$1\b/${1}_withdrawn/g" "$donor.lean" > "$out/src/$donor.lean"
    test "$(grep -c "^theorem ${1}_withdrawn" "$out/src/$donor.lean")" = 1
    compile "$out/src" "$donor"
  }
  for name in isLeast_sensors_line isLeast_sensors_ring; do
    echo "== without $name"
    rename "$name"
    code=0; lean -R "$agri/Bridges" "${strict[@]}" "$bridge" > "$out/without.log" 2>&1 || code=$?
    grep -m3 error "$out/without.log" || true
    test "$code" = 1
    grep -Eq "Unknown (identifier|constant) .*$name" "$out/without.log"
  done
  echo '== without an unrelated theorem, lipschitzWith_tent'
  rename lipschitzWith_tent
  compile "$agri/Bridges" FieldProbes
  echo '== donor restored'
  cp "$donor.lean" "$out/src/$donor.lean"
  compile "$out/src" "$donor"
  compile "$agri/Bridges" FieldProbes
  test "$(sha256sum "$bridge")" = "$before"

  # Each edit makes a false statement or drops a hypothesis the proof uses; the proof has to break.
  try() {
    sed "$1" "$bridge" > "$out/Edited.lean"
    if cmp -s "$bridge" "$out/Edited.lean"; then echo "edit matched nothing: $1"; exit 1; fi
    code=0; lean -R "$out" -DautoImplicit=false "$out/Edited.lean" > "$out/edited.log" 2>&1 || code=$?
    if [ "$code" != 1 ]; then echo "exit $code: $1"; exit 1; fi
    echo "== $1"; grep -m2 error "$out/edited.log"
  }
  try '/^theorem isLeast_probes_row/,/:= by/s/2 \* e < c - A - w/2 * e ≤ c - A - w/'
  try '/^theorem isLeast_probes_row/,/:= by/s/ (hT : 0 < T)//'
  try '/^theorem isLeast_probes_row/,/:= by/s/(2 \* k + 1)/(k + 1)/'
  try '/^theorem isLeast_probes_circle/,/:= by/s/ (hlong : c - A - w - 2 \* e ≤ L \* T)//'
  try '/^theorem isLeast_probes_circle/,/:= by/s/(2 \* k + 1)/(k + 1)/'
  try '/^theorem exists_goodRule_iff/,/:= by/s/((c - A - w) \/ 2)/((c - A - w) \/ 3)/'
  try '/^theorem no_goodRule/,/:= by/s/ (hL : 0 < L)//'
  try '/^theorem no_goodRule/,/:= by/s/= 2 \* e)/= 3 * e)/'
  try '/^theorem row_example/,/:= by/s/W} 27/W} 25/'
  try '/^theorem circle_example/,/:= by/s/W} 25/W} 24/'

  python3 -I - "$out" "$bridge" <<'PY'
import pathlib, re, subprocess, sys
folder = pathlib.Path(sys.argv[1])
src = pathlib.Path(sys.argv[2]).read_text()
assert not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b", src)
names = re.findall(r"^(?:theorem|def|instance) ([\w.]+)", src, re.M)
assert len(names) == len(set(names)) == 9, (len(names), names)
names = ["AgriLib.FieldProbes." + n for n in names]
names += ["WaveLib.Recovery." + n for n in ("isLeast_sensors_line", "isLeast_sensors_ring")]
audit = folder / "ProbeAudit.lean"
audit.write_text("import FieldProbes\n" + "".join(f"#print axioms {n}\n" for n in names))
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
  leanchecker --verbose --fresh FieldProbes > "$out/fresh.log" 2>&1 || { tail -40 "$out/fresh.log"; exit 1; }
  tail -3 "$out/fresh.log"
fi
