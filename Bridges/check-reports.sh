#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Run from the AgriLib checkout under lake env after building the tests.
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
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/ReportLottery.olean" Bridges/ReportLottery.lean
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/ExpectedLottery.olean" Bridges/ExpectedLottery.lean
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/CreditLottery.olean" Bridges/CreditLottery.lean
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/FinancedReports.olean" Bridges/FinancedReports.lean
lean -R Bridges -DautoImplicit=false -DwarningAsError=true -o "$out/ReportLending.olean" Bridges/ReportLending.lean
python3 - "$out" <<'PY'
import re,sys,pathlib
out=pathlib.Path(sys.argv[1])
audit=['import AgriLibTest.ReportBudget','import ReportLottery','import AgriLibTest.ReportGap','import ReportLending','import AgriLibTest.CreditLine','import AgriLibTest.Lending']
for module in ['AgriLib/ReportBudget','AgriLib/ReportSelection','AgriLib/OptimalReporting',
               'AgriLibTest/ReportBudget','Bridges/ReportLottery','AgriLib/ExpectedBudget',
               'AgriLib/ReportDual','AgriLibTest/ReportGap','Bridges/ExpectedLottery',
               'AgriLib/ReportCredit','AgriLibTest/ReportCredit','Bridges/CreditLottery',
               'AgriLib/CreditLine','AgriLibTest/CreditLine','Bridges/FinancedReports',
               'AgriLib/Lending','AgriLibTest/Lending','Bridges/ReportLending']:
    s=pathlib.Path(module+'.lean').read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b',s)
    ns=re.search(r'^namespace (\S+)',s,re.M)[1]
    names=re.findall(r'^(?:public )?(?:theorem|def) (\w+)',s,re.M)
    assert names
    audit.extend('#print axioms '+ns+'.'+n for n in names)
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
for mod in AgriLib.ReportBudget AgriLib.ReportSelection AgriLib.OptimalReporting AgriLibTest.ReportBudget ReportLottery AgriLib.ExpectedBudget AgriLib.ReportDual AgriLibTest.ReportGap ExpectedLottery AgriLib.ReportCredit AgriLibTest.ReportCredit CreditLottery AgriLib.CreditLine AgriLibTest.CreditLine FinancedReports AgriLib.Lending AgriLibTest.Lending ReportLending; do
  leanchecker -v "$mod"
done
printf 'import ReportLottery\nimport ReportLending\nimport AgriLibTest.Lending\nimport AgriLibTest.CreditLine\nimport AgriLibTest.ReportGap\n' > "$out/ReportReplay.lean"
lean -R "$out" -o "$out/ReportReplay.olean" "$out/ReportReplay.lean"
leanchecker --fresh -v ReportReplay
