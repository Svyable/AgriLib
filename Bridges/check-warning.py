# SPDX-License-Identifier: 0BSD
"""Exercise the actual offline desk in a browser on the Actions runner."""
from pathlib import Path
import shutil
import subprocess
import tempfile

page = Path("docs/GrainWarningDesk.html").read_text()
checks = """
function check(ok, reason) { if (!ok) throw Error(reason) }
for (const [i,expected] of [[0,[16,12,16,16]],[1,[16,12,16,12]],
 [2,[16,12,16,8]],[3,[24,16,8,24]],[4,[8,8,8,8]]]) {
 buttons[i].click()
 check(String(state.costs)===String(expected),'preset '+i)
 check($('winner').textContent.length>0,'empty result')
}
inputs[0].value=16
inputs[0].dispatchEvent(new Event('input'))
check(state.N===16,'slider')
let count=0
for(let N=1;N<=16;N++)for(let m=1;m<=N;m++)
for(let s=0;s<=128;s++)for(let t=0;t<=8;t++){
 const r=calculate([N,m,s,t,128,8-t])
 check(r.dominates===(r.costs[1]<Math.min(...r.costs.slice(2))),'comparison')
 check(Math.max(...r.groups.map(x=>x.length))===r.l,'groups')
 check(r.costs[1]===r.l*8-Math.min(s,r.l*t),'budget')
 count++
}
check(count===157896,'coverage')
document.body.dataset.verified=String(count)
"""
with tempfile.TemporaryDirectory() as d:
    test = Path(d) / 'check.html'
    test.write_text(page.replace('</html>', '<script>'+checks+'</script></html>'))
    chrome = shutil.which('google-chrome') or shutil.which('chromium')
    result = subprocess.run([chrome, '--headless', '--disable-gpu', '--no-sandbox',
                             '--user-data-dir='+d+'/profile','--dump-dom',test.as_uri()],
                            text=True, capture_output=True, check=True, timeout=60)
    if 'data-verified="157896"' not in result.stdout:
        raise RuntimeError(result.stderr[-1500:] + result.stdout[:400])
    print('Passed five presets, slider input and 157896 model comparisons.')
