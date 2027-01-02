#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Run from the AgriLib checkout under lake env after building AgriLib.ReportDual.
set -euo pipefail
mel=$(realpath "$1")
test "$(git -C "$mel" rev-parse HEAD)" = 2c0d693ea541630ad2179f0624014a202db31c18
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for file in MathEconLib/ForMathlib/WeightedSum MathEconLib/Probability/FinDist/{Basic,Expect}; do
  mkdir -p "$out/$(dirname "$file")"
  lean -R "$mel" -o "$out/$file.olean" "$mel/$file.lean"
done
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/PooledReports.olean" Bridges/PooledReports.lean
python3 - "$out" <<'PY'
import re,sys,pathlib
out=pathlib.Path(sys.argv[1])
s=pathlib.Path('Bridges/PooledReports.lean').read_text()
assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|axiom|constant)\b',s)
ns=re.search(r'^namespace (\S+)',s,re.M)[1]
names=re.findall(r'^(?:public )?(?:theorem|def) (\w+)',s,re.M)
assert {'common_price','crosses_cap','gain_upper','flags_attain'} <= set(names)
audit=['import PooledReports'] + ['#print axioms '+ns+'.'+n for n in names]
(out/'ReportAudit.lean').write_text('\n'.join(audit)+'\n')
PY
lean -DwarningAsError=true "$out/ReportAudit.lean" | tee "$out/results"
python3 - "$out" <<'PY'
import re,sys,pathlib
out=pathlib.Path(sys.argv[1])
names=re.findall(r'#print axioms (\S+)',(out/'ReportAudit.lean').read_text())
results=(out/'results').read_text()
for n in names:
    m=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",results)
    if m: assert set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},n
    else: assert "'"+n+"' does not depend on any axioms" in results,n
print('Audited',len(names),'declarations')
PY
leanchecker -v PooledReports
leanchecker --fresh -v PooledReports
# Compile a control copy of MEL with the mixture identity renamed. The
# unchanged application must then fail at its use of this exact theorem.
mkdir -p "$out/control"
cp -R "$out/MathEconLib" "$out/control/"
api=MathEconLib/Probability/FinDist/Expect
sed 's/expect_mixture/control_mixture/g' "$mel/$api.lean" > "$out/control/$api.lean"
lean -R "$out/control" -o "$out/control/$api.olean" "$out/control/$api.lean"
if LEAN_PATH="$out/control:$LEAN_PATH" lean -R Bridges -DautoImplicit=false Bridges/PooledReports.lean > "$out/control.log" 2>&1; then
  echo "Missing MEL theorem went undetected"
  exit 1
fi
use=$(grep -n 'FinDist.expect_mixture' Bridges/PooledReports.lean | cut -d: -f1)
grep -F "PooledReports.lean:$use:" "$out/control.log" | grep -Ei 'unknown|invalid field' | grep -F 'expect_mixture'
echo "Negative control passed"
