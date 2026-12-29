# SPDX-License-Identifier: 0BSD
"""Run the actual offline page in Chrome, including an independent labeled search."""
from pathlib import Path
import shutil
import subprocess
import tempfile

page = Path("docs/BandwidthDesk.html").read_text()
checks = """
function check(x,reason){if(!x)throw Error(reason)}
for(const [i,b,c] of [[0,1,[6,4,2]],[1,1,[12,6,6,6]],[2,null,[6,6,6]],[3,2,[6,4,2]]]){
 document.querySelectorAll('nav button')[i].click()
 check(report.minBits===b,'word '+i)
 check(String(report.curve.map(x=>x.required))===String(c),'curve '+i)
}
preset(0)
$('power').click()
$('cap').value=5
$('cap').dispatchEvent(new Event('input',{bubbles:true}))
check(report.minBits===2,'energy')
$('stock').value=6
$('rate').value=2
for(const [capacity,want] of [[6,null],[7,2],[10,2],[11,1],[14,1],[15,0]]){
 $('cap').value=capacity
 $('cap').dispatchEvent(new Event('input',{bubbles:true}))
 check(report.minBits===want,'capacity '+capacity)
 check(report.battery.limitTonnes===(capacity-3)/2,'unit conversion')
}
$('n').value=6
$('n').dispatchEvent(new Event('change'))
let input=document.querySelector('[data-i="5"]')
input.value=9
input.dispatchEvent(new Event('input',{bubbles:true}))
check(report.minBits===null,'district')
check(document.body.scrollWidth<=window.innerWidth,'width')
let count=0
for(let n=1;n<=5;n++)for(let u=0;u<3**n;u++){
 let a=Array.from({length:n},(_,j)=>1+Math.floor(u/3**j)%3), rows=solve(a,false)
 for(let k=1;k<=n;k++){
  let best=Infinity
  for(let z=0;z<k**n;z++){
   let loads=Array(k).fill(0),q=z
   for(let v of a){loads[q%k]+=v;q=Math.floor(q/k)}
   best=Math.min(best,Math.max(...loads))
  }
  check(rows[k-1].cost===best,'optimum '+a+' at '+k);count++
 }
}
document.body.dataset.passed=String(count)
"""
with tempfile.TemporaryDirectory() as d:
    target = Path(d)/'test.html'
    target.write_text(page.replace('</script>', checks + '</script>'))
    chrome = shutil.which('google-chrome') or shutil.which('chromium')
    result = subprocess.run([chrome,'--no-sandbox','--headless','--disable-gpu',
        '--window-size=390,844','--user-data-dir='+d+'/profile','--dump-dom',target.as_uri()],
        text=True, capture_output=True, check=True, timeout=90)
    assert 'data-passed="1641"' in result.stdout, result.stderr[-2000:]
    print('Browser and 1641 independent labeled comparisons passed')
