// SPDX-License-Identifier: 0BSD
const assert = require('node:assert/strict');
const html = require('node:fs').readFileSync(process.argv[2] || 'docs/seed.html','utf8');
const stand = require('node:vm').runInNewContext(html.split('<script id="engine">')[1].split('</script>')[0] + '\n;stand');
assert.equal(stand(200,499,80,50).established,1996000);
assert.equal(stand(200,500,80,50).established,2000000);
assert.equal(stand(200,500,80,50).alone,250);
assert.equal(stand(1,2,60,50).exact,'10/3');
assert.equal(stand(1000000,0,1,1).minimum,10000000000);
for (const invalid of [[0,-1,80,100],[0,1,101,0],[1.5,0,80,50],[1,0,50,NaN],[0,1e11,0,0]]) {
  assert.throws(()=>stand(...invalid));
}
let cases=0;
for (const t of [0,1,13,200,999983,1000000]) {
  for (let g=0;g<=100;g++) for(let s=0;s<=100;s++) {
    const {minimum:n,alone}=stand(t,0,g,s);
    // Independently cross-multiply in BigInt, including both sides of the integer threshold.
    const target=BigInt(t)*10000n;
    for(const [m,r] of [[n,BigInt(g)*BigInt(s)],[alone,BigInt(g)*100n]]){
      if (r===0n && t>0) assert.equal(m,null);
      else {
        assert.ok(Number.isSafeInteger(m) && m>=0);
        assert.ok(BigInt(m)*r>=target);
        if(m) assert.ok(BigInt(m-1)*r<target);
      }
    }
    cases++;
  }
}
console.log('Seed Desk passed '+cases+' threshold checks across every integer percentage pair.');
