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
const ids=['task-search','task-family','task-difficulty','task-clear','task-results','task-count'];
const nodes=Object.fromEntries(ids.map(n=>[n,new E()]));
const lineageJump=new E('a'); lineageJump.getAttribute=()=> '#A071';
nodes['task-family'].value='all'; nodes['task-difficulty'].value='all';
vm.runInNewContext(fs.readFileSync(require('path').join(__dirname,'tasks/tasks.js'),'utf8'), {
  document:{getElementById:id=>nodes[id]||nodes['task-results'].children.find(x=>x.id===id),
    createElement:tag=>new E(tag),querySelectorAll:()=>[lineageJump],currentScript:{dataset:{tasks:'taskData',catalog:'catalogData'}}},
  location:{hash:''},fetch:async url=>({ok:true,json:async()=>url==='taskData'?payload:catalog}),
  Map,Set
});
(async()=>{
  await new Promise(r=>setTimeout(r,10));
  const n=payload.tasks.length;
  assert.equal(n,100);
  assert.equal(nodes['task-count'].textContent,'100 of 100 seed tasks');
  const first=nodes['task-results'].children.find(x=>x.id==='A001');
  assert.ok(first);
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
  const fallbackNodes=Object.fromEntries(ids.map(n=>[n,new E()]));
  fallbackNodes['task-family'].value='all'; fallbackNodes['task-difficulty'].value='all';
  vm.runInNewContext(fs.readFileSync(require('path').join(__dirname,'tasks/tasks.js'),'utf8'), {
    document:{getElementById:id=>fallbackNodes[id],createElement:tag=>new E(tag),
      currentScript:{dataset:{tasks:'taskData',catalog:'catalogData'}}},
    location:{hash:''},fetch:async url=>{if(url==='catalogData')throw Error('optional catalog offline');return {ok:true,json:async()=>payload};},
    Map,Set
  });
  await new Promise(r=>setTimeout(r,10));
  assert.equal(fallbackNodes['task-count'].textContent,'100 of 100 seed tasks');
  assert.ok(fallbackNodes['task-results'].children[0].children.some(x=>x.textContent.includes('Definition not confirmed')));
  console.log('100 task cards, exact checked definition source and status, dependency navigation, filters, search, Escape, empty state and optional catalog fallback passed.');
})().catch(e=>{console.error(e);process.exit(1)});
