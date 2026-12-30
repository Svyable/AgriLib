// SPDX-License-Identifier: 0BSD
// Cheap DOM contract test; not a substitute for visual browser testing.
const fs = require('fs');
const vm = require('vm');
const assert = require('node:assert/strict');
class Element {
  constructor(tag = 'div') {
    this.tag = tag;
    this.value = '';
    this.textContent = '';
    this.style = {};
    this.attrs = {};
    this.children = [];
    this.events = {};
    this.classList = { toggle() {} };
  }
  focus() { this.focused = true; }
  addEventListener(n, fn) { this.events[n] = fn; }
  setAttribute(k, v) { this.attrs[k] = v; }
  append(...x) { this.children.push(...x); }
  replaceChildren() { this.children = []; }
  get options() { return this.children; }
}
const ids = ['stock','stock-value','shortage','cost','meter-fill','verdict','plot-guide',
  'plot-point','plot-label','proof-receipt','theorem-search','theorem-family',
  'catalog-results','catalog-count','theorem-role','catalog-more','catalog-clear',
  'result-total','example-total','definition-total'];
const nodes = Object.fromEntries(ids.map(id => [id, new Element()]));
nodes.stock.value = '1';
nodes['theorem-family'].value = 'all';
for (const value of ['all','Feasibility','Procurement','Regression']) {
  const o = new Element('option');
  o.value = value;
  nodes['theorem-family'].append(o);
}
const data = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
vm.runInNewContext(fs.readFileSync(require('path').join(__dirname, 'app.js'), 'utf8'), {
  document: {getElementById: x => nodes[x], createElement: t => new Element(t),
    currentScript: {dataset: {catalog: 'catalog-versioned.json'}}},
  Number, Math, Set, URLSearchParams, location:{search:'?q=A007'}, history:{replaceState(){}}, fetch: async url => {
    assert.equal(url, 'catalog-versioned.json');
    return {ok: true, json: async () => data};
  }
});
(async () => {
  await new Promise(r => setTimeout(r, 10));
  for (const [x, shortage, cost, px, py] of
    [[0,'2','8',42,28],[1,'1','4',110.5,82],[1.25,'0.75','3',127.625,95.5],
     [2,'0','0',179,136],[4,'0','0',316,136]]) {
    nodes.stock.value = String(x);
    nodes.stock.events.input();
    assert.equal(nodes.shortage.textContent, shortage);
    assert.equal(nodes.cost.textContent, cost);
    assert.equal(nodes['plot-point'].attrs.cx, px);
    assert.equal(nodes['plot-point'].attrs.cy, py);
  }
  const n = data.entries.length;
  const query = nodes['theorem-search'], role = nodes['theorem-role'];
  const more = nodes['catalog-more'], results = nodes['catalog-results'];
  const reset = () => nodes['catalog-clear'].events.click({preventDefault(){}});
  assert.equal(query.value, 'A007');
  const seed = data.entries.filter(e => e.seedIds.includes('A007'));
  assert.ok(seed.length > 1);
  assert.equal(nodes['catalog-count'].textContent, seed.length + ' of ' + n + ' declarations');
  reset();
  assert.ok(query.focused);
  assert.equal(results.children.length, Math.min(24,n));
  for (let j=0; !more.hidden && j<n; j+=24) more.events.click();
  assert.equal(results.children.length, n);
  for (const [id,kind] of [['result-total','source-theorem'],['example-total','regression-theorem'],
                           ['definition-total','definition']]) {
    assert.equal(+nodes[id].textContent,data.entries.filter(e => e.role === kind).length);
  }
  const checked = data.entries.filter(x=>x.status==='kernel-checked-definition').length;
  assert.equal(nodes['catalog-results'].children.filter(x=>x.children.some(y=>y.textContent==='KERNEL-CHECKED DEFINITION · NOT A THEOREM')).length, checked);
  const pinned = data.entries.filter(x=>x.status==='pinned-proof');
  const regressions = pinned.filter(x=>x.role==='regression-theorem');
  assert.equal(nodes['catalog-results'].children.filter(x=>x.children.some(y=>y.textContent==='PINNED REGRESSION PROOF · MATCHED SOURCE')).length, regressions.length);
  for (const batch of data.proofReceipts) {
    assert.ok(nodes['proof-receipt'].children.some(x=>x.href===batch.receiptPath));
    assert.ok(nodes['proof-receipt'].children.some(x=>x.href==='https://github.com/Svyable/AgriLib/actions/runs/'+batch.ciRun));
    assert.equal(pinned.filter(x=>x.receiptId===batch.receiptId).length,batch.matchedCount);
  }
  for (const e of pinned) {
    const item = nodes['catalog-results'].children.find(x=>x.children.some(y=>y.textContent===e.name));
    assert.ok(item.children.some(x=>x.href==='https://github.com/Svyable/AgriLib/actions/runs/'+e.ciRun));
    assert.equal(item.children.at(-1).href,'https://github.com/Svyable/AgriLib/blob/'+e.sourceCommit+'/'+e.file+'#L'+e.line);
  }
  for (const k of ['source-theorem','regression-theorem','definition','source-only']) {
    role.value=k;
    role.events.change();
    const expected = data.entries.filter(e=>e.role===k || e.status===k).length;
    assert.equal(nodes['catalog-count'].textContent, expected + ' of ' + n + ' declarations');
  }
  reset();
  query.value='marketable_target_iff';
  query.events.input();
  const first = results.children[0];
  assert.ok(first.children.some(x => x.textContent==='AgriLib.Yield.marketable_target_iff'));
  const panel = first.children.find(x=>x.tag==='details');
  assert.ok(panel.children.some(x=>x.tag==='pre' && x.textContent.includes('y < p')));
  assert.ok(panel.children.some(x=>x.href==='tasks/#A065'));
  if(data.libraryAudit) {
    const covered = data.entries.filter(e=>e.libraryReplay);
    assert.equal(covered.length, data.libraryAudit.matchedCount);
    assert.ok(covered.every(e=>Array.isArray(e.axioms) && e.status!=='source-only'));
  }
  reset();
  assert.equal(nodes['catalog-count'].textContent, n + ' of ' + n + ' declarations');
  if (n) {
    const e = data.entries[0];
    nodes['theorem-family'].value = e.family;
    nodes['theorem-family'].events.change();
    const familyCount = data.entries.filter(x => x.family === e.family).length;
    assert.equal(nodes['catalog-count'].textContent, familyCount + ' of ' + n + ' declarations');
    nodes['theorem-family'].value = 'all';
    nodes['theorem-search'].value = e.name;
    nodes['theorem-search'].events.input();
    assert.ok(nodes['catalog-results'].children.some(item =>
      item.children.at(-1).href.includes('/blob/' + e.sourceCommit + '/' + e.file + '#L')));
    nodes['theorem-search'].events.keydown({key:'Escape'});
    assert.equal(nodes['catalog-count'].textContent, n + ' of ' + n + ' declarations');
  }
  nodes['theorem-search'].value = 'ZZZ never matches source declaration ZZZ';
  nodes['theorem-search'].events.input();
  assert.equal(nodes['catalog-count'].textContent, '0 of ' + n + ' declarations');
  console.log('Slider and plot boundaries, family filter, source link, search and Escape/empty state passed.');
})().catch(e => { console.error(e); process.exit(1); });
