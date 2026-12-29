#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Run from the repository root under lake env with the pinned MEL checkout.
set -euo pipefail
mel=$(realpath "$1")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out"/{AgriLib,Bridges,MathEconLib/{ForMathlib,Probability/FinDist}}
opts=(-DautoImplicit=false -DwarningAsError=true)
for src in MathEconLib/ForMathlib/WeightedSum MathEconLib/Probability/FinDist/{Basic,Expect}; do
  case "$src" in
    */WeightedSum) blob=5f21f5e62f7d11f26317d0418c490ac48a95fb88 ;;
    */Basic) blob=36bc6d6a90286e559d55967aff466b1f803e8685 ;;
    */Expect) blob=5ae3a165ab86b3583a4bea978e75c2b74f3325b3 ;;
  esac
  test "$(git hash-object "$mel/$src.lean")" = "$blob"
  # Pinned MEL Basic uses the deprecated stdSimplex spelling. Keep warnings visible there.
  lean -R "$mel" -DautoImplicit=false -o "$out/$src.olean" "$mel/$src.lean"
done
for src in AgriLib/{Risk,DownsideReport,ReportSpread,ReportCover} Bridges/{CompressedCall,CallAudit}; do
  lean "${opts[@]}" -o "$out/$src.olean" "$src.lean" | tee -a "$out/check.log"
done
python3 - "$out/check.log" <<'PY'
import re,sys
groups=re.findall(r'depends on axioms: \[([^\]]*)\]',open(sys.argv[1]).read())
assert len(groups)==9
for group in groups:
    assert set(group.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
PY
for m in AgriLib.ReportCover Bridges.CompressedCall Bridges.CallAudit; do
  leanchecker -v "$m"
  echo "$m replay exit 0"
done
