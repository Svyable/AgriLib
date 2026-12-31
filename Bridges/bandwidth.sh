#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Run at AgriLib root after installing the pinned toolchain.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir -p "$dir"/{WaveLib/Seed,EnergyLib/Storage}
fetch() {
  curl --retry 4 -fsSL "https://raw.githubusercontent.com/Svyable/$1/$2/$3.lean" -o "$dir/$3.lean"
  test "$(git hash-object "$dir/$3.lean")" = "$4"
}
fetch WaveLib 0a196e9105e9ad377964d272525d2652c6bf71e4 WaveLib/Seed/Quantization 0e6c0db5522ee53bb1c7faee215d69afd9cb74d7
fetch EnergyLib c9431f947fadf5aa7d8024e578e459605c7aa012 EnergyLib/Storage/PrefixCapacity 85f1f3403c54d3a76807c43746d6f7726e7593bf
# Narrow the umbrella import for targeted cache retrieval. No declaration edits.
sed -i 's/^public import Mathlib$/public import Mathlib.Algebra.Order.Archimedean.Real.Basic\npublic import Mathlib.Algebra.BigOperators.Group.Finset.Basic/' "$dir/WaveLib/Seed/Quantization.lean"
cp Bridges/{Three,Native}.lean "$dir"
mapfile -t imports < <(sed -nE 's/^(public )?import (Mathlib\.[[:alnum:]_.]+)$/\2/p' AgriLib/{SeasonsStorage,GrainReserve,Warning,Bandwidth}.lean "$dir"/*/*/*.lean |sort -u)
lake exe cache get "${imports[@]}"
lake build AgriLib.Bandwidth
export LEAN_PATH="$dir:$(lake env printenv LEAN_PATH)"
cd "$dir"
for f in WaveLib/Seed/Quantization EnergyLib/Storage/PrefixCapacity Three Native; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for m in AgriLib.Warning AgriLib.Bandwidth Three Native; do leanchecker -v "$m"; done
cat > Audit.lean <<'LEAN'
import Native
open GrainWarning
#print axioms safe_iff
#print axioms shock_cost
#print axioms retained
#print axioms four_iff
#print axioms pairs
#print axioms blind
#print axioms oneBit
#print axioms encoder_iff
#print axioms erasure
#print axioms design_iff
#print axioms curve_iff
#print axioms more
#print axioms bits_iff
#print axioms finite_iff
#print axioms word_iff
#print axioms battery_iff
#print axioms powered_iff
#print axioms powered_three
open Three
#print axioms Three.one
#print axioms Three.floorTwo
#print axioms Three.two
#print axioms Three.enough
#print axioms Three.curve
#print axioms Three.fourTonnes
#print axioms Three.bits
LEAN
lean -DwarningAsError=true Audit.lean | tee receipt.log
python3 - <<'PY'
import re
from pathlib import Path
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path('receipt.log').read_text())
assert len(rows) == len({name for name, _ in rows}) == 25, rows
for name, axioms in rows:
    assert set(axioms.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, name
print('25 named axiom audits passed')
PY
