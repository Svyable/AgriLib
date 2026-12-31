#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the AgriLib root, lake env bash Bridges/check-sharing.sh /path/to/matheconlib
set -euo pipefail
mel=$(realpath "$1")
src=MathEconLibExamples/Choice/AidEntry
test "$(git hash-object "$mel/$src.lean")" = ccabebc2a645c666a07982b05e8808a5c2885f17
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/MathEconLibExamples/Choice"
export LEAN_PATH="$out:$LEAN_PATH"
echo "AgriLib $(git rev-parse HEAD) / AidEntry $(git hash-object "$mel/$src.lean")"
lean -R "$mel" -DwarningAsError=true -DautoImplicit=false -o "$out/$src.olean" "$mel/$src.lean"
for unit in MathEconLib/ForMathlib/LinearAlgebra/Farkas MathEconLib/Optimization/FiniteLP; do
  case "$unit" in
    */Farkas) blob=973560bb6f1bbc63886c7376d244f4af2b13a517 ;;
    */FiniteLP) blob=a66d1623c69177d421745c5bafa07616261a746d ;;
  esac
  test "$(git hash-object "$mel/$unit.lean")" = "$blob"
  mkdir -p "$out/$(dirname "$unit")"
  lean -R "$mel" -DwarningAsError=true -DautoImplicit=false -o "$out/$unit.olean" "$mel/$unit.lean"
done
for name in SharingCuts ConnectionValue SharingExample SpaceTime Silo Advance RoadAlert Interaction Stage; do
  lean -R Bridges -DwarningAsError=true -DautoImplicit=false -o "$out/$name.olean" "Bridges/$name.lean"
done
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
out=Path(sys.argv[1])
audit=['import SharingExample','import Silo','import Advance','import RoadAlert','import Interaction','import Stage']
for path in ['AgriLib/Sharing','AgriLibTest/Sharing','Bridges/SharingCuts','Bridges/ConnectionValue','Bridges/SharingExample','Bridges/SpaceTime','Bridges/Silo','Bridges/Advance','Bridges/RoadAlert','Bridges/Interaction','Bridges/Stage']:
    text=Path(path+'.lean').read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(axiom|constant)\b',text,re.M)
    ns=re.search(r'^namespace (\S+)',text,re.M)[1]
    names=re.findall(r'^(?:theorem|def|structure) (\w+)',text,re.M)
    assert names
    audit.extend('#print axioms '+ns+'.'+x for x in names)
(out/'Audit.lean').write_text('\n'.join(audit)+'\n')
PY
lean -DwarningAsError=true "$out/Audit.lean" | tee "$out/audit.log"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
out=Path(sys.argv[1])
log=(out/'audit.log').read_text()
names=re.findall(r'#print axioms (\S+)',(out/'Audit.lean').read_text())
for n in names:
    hit=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",log)
    if hit:
        assert set(map(str.strip,hit[1].split(','))) <= {'propext','Classical.choice','Quot.sound'},n
    else:
        assert "'"+n+"' does not depend on any axioms" in log,n
print('Audited',len(names),'declarations.')
PY
for name in MathEconLibExamples.Choice.AidEntry AgriLib.Sharing AgriLibTest.Sharing SharingCuts ConnectionValue SharingExample \
    MathEconLib.ForMathlib.LinearAlgebra.Farkas MathEconLib.Optimization.FiniteLP SpaceTime Silo Advance RoadAlert Interaction Stage; do
  leanchecker -v "$name"
  echo "$name replay exit 0"
done
bash Bridges/check-call.sh "$mel"
