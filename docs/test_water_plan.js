// SPDX-License-Identifier: 0BSD
// Independent finite checks for the four-date example and its two-farm client.
// Run with node docs/test_water_plan.js. No calculator or Lean output is imported.
"use strict";
const assert = require("node:assert/strict");

function checkAllocation() {
  let plans = 0;
  for (let n = 0; n <= 9; n++) for (let m = 0; m <= 9; m++) {
    for (let q = 0; q <= 25; q++) {
      let best = Infinity, error = Infinity;
      for (let x = 0; x <= q; x++) {
        const y = q - x;
        const deficit = Math.max(0, n - x) + Math.max(0, m - y);
        const excess = Math.max(0, x - n) + Math.max(0, y - m);
        const absolute = Math.abs(n - x) + Math.abs(m - y);
        const misdirected = Math.min(deficit, excess);
        assert.equal(deficit, Math.max(0, n + m - q) + misdirected);
        assert.equal(absolute, Math.abs(n + m - q) + 2 * misdirected);
        assert.equal(deficit === Math.max(0, n + m - q),
          (x >= n && y >= m) || (x <= n && y <= m));
        best = Math.min(best, deficit);
        error = Math.min(error, absolute);
        plans++;
      }
      assert.equal(best, Math.max(0, n + m - q));
      assert.equal(error, Math.abs(n + m - q));
    }
  }
  return plans;
}

const weather = [[2, 5], [-12, -12], [3, 8], [4, 7]];
// Half-unit grid for diversions and stocks. Retain as much as possible.
// Enumerate each weather history directly, including stress during the refill.
function survives(shocks, capacity, available, v) {
  const first = Math.min(2 * capacity, 2 * available - v);
  if (first < 0) return false;
  for (let mask = 0; mask < 16; mask++) {
    const path = weather.map((row, i) => (mask >> i) & 1);
    if (path.reduce((a, b) => a + b, 0) > shocks) continue;
    let stock = first;
    for (let i = 0; i < weather.length; i++) {
      stock = Math.min(2 * capacity, stock - 2 * weather[i][path[i]]);
      if (stock < 0) return false;
    }
  }
  return true;
}

// At efficiency 4/5, v half-units diverted give 2v fifth-units delivered.
// Enumerate all deliveries to the two farms with needs 3 and 5.
function plansFor(shocks, capacity, available) {
  const offers = [];
  for (let v = 0; v <= 24; v++) {
    if (30 * v > 660 || !survives(shocks, capacity, available, v)) continue;
    const powerBill = 1 + v;
    const waterBill = 3 + Math.min(v, 16) / 2 + Math.max(v - 16, 0);
    let deficit = Infinity;
    for (let x = 0; x <= 2 * v; x++) {
      const y = 2 * v - x;
      deficit = Math.min(deficit, Math.max(0, 15 - x) + Math.max(0, 25 - y));
    }
    offers.push({ powerBill, waterBill, deficit });
  }
  return offers;
}

// Closed form, independently of the forward simulator. The two series
// come from the worst initial draw and worst consecutive draw, respectively.
function formula(shocks, capacity, available, power, water) {
  const opening = [2, 5, 5][shocks];
  const tank = [7, 12, 15][shocks];
  const cap = Math.min(24, 22, power - 1, water <= 11 ? 2 * (water - 3) : 16 + water - 11,
    2 * (available - opening));
  if (capacity < tank || cap < 0) return Infinity;
  return Math.max(0, 40 - 2 * cap);
}

let infeasible = 0, short = 0, full = 0;
for (let k = 0; k <= 2; k++) for (let c = 0; c <= 18; c++) {
  for (let s = 0; s <= 20; s++) {
    const offers = plansFor(k, c, s);
    for (let p = 0; p <= 30; p++) for (let w = 0; w <= 23; w++) {
      let best = Infinity;
      for (const offer of offers) {
        if (offer.powerBill <= p && offer.waterBill <= w) best = Math.min(best, offer.deficit);
      }
      const predicted = formula(k, c, s, p, w);
      if (best !== predicted) throw Error(JSON.stringify({k, c, s, p, w, best, predicted}));
      if (!Number.isFinite(best)) infeasible++;
      else if (best > 0) short++;
      else full++;
    }
  }
}
const allocations = checkAllocation();
assert.equal(allocations, 35100);
assert.equal(infeasible, 636048);
assert.equal(short, 238860);
assert.equal(full, 15660);
console.log({ allocations, scenarios: infeasible + short + full, infeasible, short, full });
