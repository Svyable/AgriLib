// SPDX-License-Identifier: 0BSD
// DOM construction/filter/source-link regression; visual rendering is a separate check.
const fs = require('fs');
const vm = require('vm');
const assert = require('node:assert/strict');
class E {
  constructor(tag='div') { this.tag=tag; this.value=''; this.textContent=''; this.children=[]; this.events={}; }
  append(...x) { this.children.push(...x); }
  replaceChildren() { this.children=[]; }
  addEventListener(n,fn) { this.events[n]=fn; }
  focus() {}
  scrollIntoView() {}
}
const catalog=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const payload=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const ids=['task-search','task-family','task-difficulty','task-clear','task-results','task-count','task-coverage'];
const script=fs.readFileSync(require('path').join(__dirname,'tasks/tasks.js'),'utf8');
async function loadPage(data) {
  const nodes=Object.fromEntries(ids.map(n=>[n,new E()]));
  const lineageJump=new E('a'); lineageJump.getAttribute=()=> '#A071';
  nodes['task-family'].value='all'; nodes['task-difficulty'].value='all';
  nodes['task-coverage'].textContent='—';
  await vm.runInNewContext(script, {
    document:{getElementById:id=>nodes[id]||nodes['task-results'].children.find(x=>x.id===id),
      createElement:tag=>new E(tag),querySelectorAll:()=>[lineageJump],currentScript:{dataset:{tasks:'taskData',catalog:'catalogData'}}},
    location:{hash:''},fetch:async url=>{
      if(url==='catalogData' && !data) throw Error('optional catalog offline');
      return {ok:true,json:async()=>url==='taskData'?payload:data};
    },
    Map,Set
  });
  return {nodes,lineageJump};
}
const panel = card => card.children.find(x=>x.className==='related-proofs');
(async()=>{
  const {nodes,lineageJump}=await loadPage(catalog);
  const n=payload.tasks.length;
  assert.equal(n,100);
  assert.equal(nodes['task-count'].textContent,'100 of 100 seed tasks');
  const first=nodes['task-results'].children.find(x=>x.id==='A001');
  assert.ok(first);
  for (const card of nodes['task-results'].children) {
    assert.equal(card.children.at(-1).children.at(-1).href,'../?q='+card.id+'#catalog');
    const proofs=catalog.entries.filter(e=>e.status==='pinned-proof' &&
      ['theorem','lemma'].includes(e.kind) && e.seedIds?.includes(card.id));
    const rows=panel(card)?.children.slice(1) || [];
    assert.deepEqual(rows.map(r=>r.children[1].textContent).sort(),proofs.map(e=>e.name).sort());
  }
  const source=first.children.at(-1).children[0].href;
  assert.equal(first.children[0].children.at(-1).textContent,'SEED');
  assert.ok(first.children.some(x=>x.textContent.includes('check current work')));
  assert.equal(first.children.at(-1).children[2].href,'https://github.com/Svyable/AgriLib/issues?q=A001');
  assert.equal(first.children.at(-1).children[3].href,'https://github.com/Svyable/AgriLib/pulls?q=A001');
  const expected=catalog.entries.find(e=>e.name===payload.tasks[0].declaration);
  assert.ok(expected && expected.kind === 'def');
  assert.equal(first.children.some(x=>x.textContent.includes('Kernel-checked definition')),expected.status==='kernel-checked-definition');
  assert.equal(source,'https://github.com/Svyable/AgriLib/blob/'+expected.sourceCommit+'/'+expected.file+'#L'+expected.line);
  const dependent = nodes['task-results'].children.find(x=>x.id==='A002');
  const details = dependent.children.find(x=>x.tag==='details');
  const depLink = details.children.find(x=>x.className==='task-dependencies').children.find(x=>x.tag==='a');
  depLink.events.click({preventDefault(){}});
  assert.equal(nodes['task-count'].textContent,'100 of 100 seed tasks');
  nodes['task-family'].value=payload.tasks[0].family;nodes['task-family'].events.change();
  assert.equal(nodes['task-count'].textContent,'10 of 100 seed tasks');
  nodes['task-clear'].events.click();
  nodes['task-search'].value='A100';nodes['task-search'].events.input();
  assert.equal(nodes['task-count'].textContent,'1 of 100 seed tasks');
  lineageJump.events.click({preventDefault(){}});
  assert.equal(nodes['task-count'].textContent,'100 of 100 seed tasks');
  assert.ok(nodes['task-results'].children.some(x=>x.id==='A071'));
  nodes['task-search'].events.keydown({key:'Escape'});
  assert.equal(nodes['task-count'].textContent,'100 of 100 seed tasks');
  nodes['task-difficulty'].value='advanced';nodes['task-difficulty'].events.change();
  assert.equal(nodes['task-count'].textContent,
    payload.tasks.filter(t=>t.difficulty==='advanced').length+' of 100 seed tasks');
  nodes['task-clear'].events.click();
  nodes['task-search'].value='NO_MATCH_ZZZ';nodes['task-search'].events.input();
  assert.equal(nodes['task-count'].textContent,'0 of 100 seed tasks');
  // Small fixture works on earlier inventories without seedIds as well as current ones.
  const shared={name:'Model.sharedBound',kind:'lemma',status:'pinned-proof',role:'source-theorem',
    file:'AgriLib/Model.lean',sourceCommit:'a'.repeat(40),line:41,ciRun:923,summary:'A bound.',
    seedIds:['A001','A003','A001']};
  const regression={...shared,name:'Model.boundary',role:'regression-theorem',kind:'theorem',
    file:'AgriLibTest/Model.lean',sourceCommit:'b'.repeat(40),line:18,ciRun:924,seedIds:['A001','A002']};
  const {nodes:sample}=await loadPage({entries:[
    {...expected,seedIds:['A001']},regression,shared,
    {...shared,status:'source-only',name:'Model.stale'},
    {...shared,kind:'def',name:'Model.definition'},
    {...shared,seedIds:undefined,name:'Model.untagged'}
  ]});
  const [one,two,three,four]=sample['task-results'].children;
  assert.equal(sample['task-coverage'].textContent,'2');
  assert.equal(panel(one).children[0].textContent,'Related work · 1 checked theorem · 1 checked example');
  assert.equal(panel(two).children[0].textContent,'Related work · 1 checked example');
  assert.equal(panel(three).children[0].textContent,'Related work · 1 checked theorem');
  assert.equal(panel(four),undefined);
  for(const [i,e] of [shared,regression].entries()) {
    const row=panel(one).children[i+1];
    assert.equal(row.children[0].textContent,i===0?'CHECKED THEOREM':'CHECKED EXAMPLE');
    assert.equal(row.children[1].textContent,e.name);
    const [src,run]=row.children.at(-1).children;
    assert.equal(src.href,'https://github.com/Svyable/AgriLib/blob/'+e.sourceCommit+'/'+e.file+'#L'+e.line);
    assert.equal(run.href,'https://github.com/Svyable/AgriLib/actions/runs/'+e.ciRun);
  }
  sample['task-search'].value='SHAREDBOUND';sample['task-search'].events.input();
  assert.deepEqual(sample['task-results'].children.map(card=>card.id),['A001','A003']);
  assert.ok(sample['task-results'].children.every(card=>panel(card).open));
  const {nodes:fallbackNodes}=await loadPage(null);
  assert.equal(fallbackNodes['task-coverage'].textContent,'—');
  assert.ok(fallbackNodes['task-results'].children.every(card=>!panel(card)));
  assert.equal(fallbackNodes['task-count'].textContent,'100 of 100 seed tasks');
  assert.ok(fallbackNodes['task-results'].children[0].children.some(x=>x.textContent.includes('Definition not confirmed')));
  console.log('100 task cards, catalog links, checked theorem and example attribution, exact definition source and status, dependency navigation, filters, search, Escape, empty state and optional catalog fallback passed.');
})().catch(e=>{console.error(e);process.exit(1)});
