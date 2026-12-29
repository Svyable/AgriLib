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
cp Bridges/Native.lean "$dir"
mapfile -t imports < <(sed -nE 's/^(public )?import (Mathlib\.[[:alnum:]_.]+)$/\2/p' AgriLib/{SeasonsStorage,GrainReserve,Warning,Bandwidth}.lean "$dir"/*/*/*.lean |sort -u)
lake exe cache get "${imports[@]}"
lake build AgriLib.Bandwidth
export LEAN_PATH="$dir:$(lake env printenv LEAN_PATH)"
cd "$dir"
for f in WaveLib/Seed/Quantization EnergyLib/Storage/PrefixCapacity Native; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for m in AgriLib.Warning AgriLib.Bandwidth Native; do leanchecker -v "$m"; done
