// SPDX-License-Identifier: 0BSD
// Test the arithmetic shipped in the standalone page with no browser dependencies.
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const vm=require("node:vm");
const html=fs.readFileSync(process.argv[2] || "docs/yield.html","utf8");
const source=html.split('<script id="engine">')[1].split('</script>')[0];
const {solve,display,fraction}=vm.runInNewContext(source+"\n;({solve,display,fraction})");
const standard={target:"21.6",input:4,half:4,potential:10,water:7,nutrient:8,area:5,grade:80,loss:10};
const scenario=patch=>solve({...standard,...patch});

const base=scenario({});
assert.equal(display(base.minimum),"6");
assert.equal(display(base.trial.output),"18");
assert.equal(display(base.trial.mass),"25");
assert.equal(display(base.trial.graded),"20");
assert.equal(display(base.atMinimum.output),"21.6");
assert.equal(fraction(base.atMinimum.output),"108/5");
assert.equal(scenario({input:"5.999999"}).met,false);
assert.equal(scenario({input:6}).met,true);
assert.equal(scenario({input:"6.000001"}).met,true);
assert.equal(scenario({water:6,nutrient:6,input:6}).bind.length,3);
assert.equal(scenario({water:"5.999999"}).minimum,null);
assert.equal(scenario({nutrient:"5.999999"}).minimum,null);
assert.equal(scenario({target:"25.200001"}).minimum,null);
assert.equal(fraction(scenario({target:"25.2"}).minimum),"28/3");

const asymptote={water:10,nutrient:10,target:36};
assert.match(scenario(asymptote).blockers.join(" "),/asymptote/);
assert.equal(scenario(asymptote).minimum,null);
assert.equal(fraction(scenario({...asymptote,target:"35.999999"}).minimum),"143999996");
assert.equal(scenario({...asymptote,target:"36.000001"}).minimum,null);
// Marketable mass can be within 10⁻¹⁶ of the target. Do not compare displayed values.
const fine={area:".01",grade:"99.999999",loss:0,potential:"100.000001",target:1,water:120,nutrient:120};
assert.equal(fraction(scenario(fine).asymptote),"9999999999999999/10000000000000000");
assert.equal(scenario(fine).minimum,null);
const close={area:1,grade:"99.99",loss:"0.01",potential:"1.0002",target:1,water:2,nutrient:2};
assert.equal(scenario(close).minimum,null);

for(const patch of [{area:0},{grade:0},{loss:100},{potential:0},{water:0},{nutrient:0}]){
  assert.equal(scenario(patch).minimum,null);
  assert.equal(scenario(patch).trial.output.n,0n);
  const atZero=scenario({...patch,target:0});
  assert.equal(atZero.minimum.n,0n);
  assert(atZero.met);
}
for(const bad of ["","-1","1e6","NaN","Infinity","0.0000001","1,000","1/2",".","1000000.000001"])
  assert.throws(()=>scenario({target:bad}),/Marketable target/);
for(const patch of [{half:0},{grade:101},{loss:"100.000001"},{water:-1},{nutrient:"1e-4"}])
  assert.throws(()=>scenario(patch));
assert.equal(display(scenario({input:".5"}).p.input),"0.5");

// Independent forward oracle on a grid of integer scenarios. Keep gross mass
// over the common denominator (H + f) * 10000, without using the inverse.
let tested=0, attainable=0, seed=62065;
function pick(n) {
  seed=(Math.imul(1664525,seed)+1013904223)>>>0;
  return seed%n;
}
for(let i=0;i<12000;i++){
  const P=pick(15), H=1+pick(8), W=pick(15), N=pick(15), A=pick(8);
  const G=pick(101), L=pick(101), T=pick(12), f=pick(30);
  const d=H+f, scale=A*G*(100-L);
  const gross=Math.min(P*f,W*d,N*d);
  const num=BigInt(gross*scale), den=BigInt(d*10000);
  const m=solve({potential:P,half:H,water:W,nutrient:N,area:A,grade:G,loss:L,target:T,input:f});
  assert.equal(m.trial.output.n*den,num*m.trial.output.d);
  assert.equal(m.met,num>=BigInt(T)*den);
  // Increasing scenarios with integral coefficients reach any reachable
  // integer target by f = 10000*T*H, since positive slack is at least 1.
  const large=10000*T*H, D=H+large;
  const possible=Math.min(P*large,W*D,N*D)*scale>=T*D*10000;
  assert.equal(m.minimum!==null,possible);
  if(possible){
    const {n,d:q}=m.minimum;
    assert.equal(m.atMinimum.output.n,BigInt(T)*m.atMinimum.output.d);
    assert.equal(n<=BigInt(f)*q,m.met);
    // Equality and a strictly failing point just below the returned threshold.
    const responseMeets=(u,v)=>BigInt(P*scale)*u>=BigInt(10000*T)*(BigInt(H)*v+u);
    assert(responseMeets(n,q));
    if(n>0n) assert(!responseMeets(1000n*n-1n,1000n*q));
    attainable++;
  }
  tested++;
}
console.log("Yield Desk passed",tested,"forward checks including",attainable,"attainable targets.");
