// SPDX-License-Identifier: 0BSD
// Run the same standalone code that ships on Pages.
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const vm=require("node:vm");
const html=fs.readFileSync(process.argv[2] || "docs/reservoir.html", "utf8");
const code=html.split('<script id="engine">')[1].split('</script>')[0];
const api=vm.runInNewContext(code + "\n;({parseRows, sizeSeason, replay, cubic})");
const {parseRows, sizeSeason, replay, cubic} = api;
// Direct forward simulation of every affordable history. No need/tank recursion.
function verify(rows, budget) {
  const n=rows.length;
  const paths=[];
  for (let mask=0; mask<2**n; mask++) {
    let cost=0;
    const draws=rows.map((d,i) => {
      if ((mask >> i) & 1) { cost+=d.cost; return d.stress; }
      return d.normal;
    });
    if (cost<=budget) paths.push(draws);
  }
  const allows = (s,C) => s<=C && paths.every(path => {
    let v=s;
    for (const x of path) {
      v-=x;
      if (v<0) return false;
      v=Math.min(v,C);
    }
    return true;
  });
  const {opening,tank,curve}=sizeSeason(rows,budget);
  const R=opening.total, T=tank.total;
  assert(R>=0 && R<=T && allows(R,T));
  assert(permitsCertificate(opening) && permitsCertificate(tank));
  function permitsCertificate(w) {
    const shots=new Set(w.shocks);
    let spend=0,total=0;
    for(let day=w.first;day<=w.last;day++) {
      const d=rows[day-1];
      if(shots.has(day)) { spend+=d.cost; total+=d.stress; }
      else total+=d.normal;
    }
    return w.spent===spend && spend<=budget && w.total===total;
  }
  if (R>0) {
    assert(!allows(R-1,T+1));
    assert(replay(rows,opening,R-1,T+1).at(-1).short>0);
  }
  if (T>0) {
    assert(!allows(T-1,T-1));
    assert(replay(rows,tank,T-1,T-1).at(-1).short>0);
  }
  for (let b=1;b<curve.length;b++) {
    assert(curve[b-1].capacity<=curve[b].capacity && curve[b-1].opening<=curve[b].opening);
  }
  return paths.length;
}
const sample=parseRows("2,5,1\n-12,-12,1\n3,8,1\n4,7,1");
assert(sizeSeason(sample,1).opening.total===5000);
assert(sizeSeason(sample,1).tank.total===12000);
assert(sizeSeason(sample,2).tank.total===15000);
assert(sizeSeason(parseRows("0 9 2\n0 6 1\n0 5 1"),2).tank.total===11000);
assert(cubic("1.001","test")===1001);
for (const bad of ["", "1 2", "1 -1 -1", "0,1.0001,2", "1,,0", "NaN 0 0", "2.5 1 0.5", "1e4 0 0"]) {
  let failed=false;
  try {parseRows(bad);} catch {failed=true;}
  assert(failed);
}
let seed=4061, checks=0, histories=0;
function random(n) {
  seed=(Math.imul(1664525,seed)+1013904223)>>>0;
  return Math.floor(seed*n/4294967296);
}
for (let i=0;i<4000;i++) {
  const rows=Array.from({length:1+random(9)},() => ({
    normal:random(11)-6, stress:random(12)-4, cost:random(5)
  }));
  for (let b=0;b<=6;b++) {histories+=verify(rows,b); checks++;}
}
const stressTest=sizeSeason(Array.from({length:366},()=>({normal:0,stress:1e9,cost:1})),500);
assert(stressTest.tank.total===366e9 && stressTest.opening.shocks.length===366);
console.log("Passed",checks,"calendar-budget pairs across",histories,"admissible histories.");

// Independent station and distribution checks accompanying the reservoir test.
require("./test_water_plan.js");
