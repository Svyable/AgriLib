// SPDX-License-Identifier: 0BSD
(async () => {
  const script = document.currentScript;
  const taskURL = script?.dataset?.tasks || '../tasks.json';
  const catalogURL = script?.dataset?.catalog || '../catalog.json';
  const search = document.getElementById('task-search');
  const family = document.getElementById('task-family');
  const difficulty = document.getElementById('task-difficulty');
  const clear = document.getElementById('task-clear');
  const results = document.getElementById('task-results');
  const count = document.getElementById('task-count');
  const repo = 'https://github.com/Svyable/AgriLib';
  const make = (tag, text, cls) => {
    const el = document.createElement(tag);
    if (text !== undefined) el.textContent = text;
    if (cls) el.className = cls;
    return el;
  };
  try {
    const [tasksResponse, catalog] = await Promise.all([fetch(taskURL), fetch(catalogURL)
      .then(r => r.ok ? r.json() : {entries:[]}).catch(() => ({entries:[]}))]);
    if (!tasksResponse.ok) throw Error('task manifest not found');
    const tasks = (await tasksResponse.json()).tasks;
    const entries = Array.isArray(catalog?.entries) ? catalog.entries : [];
    const sources = new Map(entries.map(e => [e.name, e]));
    const related = new Map(tasks.map(t => [t.id, []]));
    const isExample = e => e.role === 'regression-theorem' || e.file?.startsWith('AgriLibTest/');
    for (const e of entries) {
      if (e.status !== 'pinned-proof' || !['theorem', 'lemma'].includes(e.kind) ||
          !Array.isArray(e.seedIds)) continue;
      for (const id of new Set(e.seedIds)) related.get(id)?.push(e);
    }
    const coverage = document.getElementById('task-coverage');
    if (coverage && entries.some(e => Array.isArray(e.seedIds))) {
      coverage.textContent = String(tasks.filter(t => related.get(t.id).some(e => !isExample(e))).length);
    }
    const leanURL = e => repo + '/blob/' + e.sourceCommit + '/' + e.file + '#L' + e.line;
    function proofDetails(proofs) {
      const examples = proofs.filter(isExample);
      const theorems = proofs.filter(e => !isExample(e));
      const counts = [];
      if (theorems.length) counts.push(theorems.length + ' checked theorem' + (theorems.length === 1 ? '' : 's'));
      if (examples.length) counts.push(examples.length + ' checked example' + (examples.length === 1 ? '' : 's'));
      const panel = make('details', undefined, 'related-proofs');
      panel.append(make('summary', 'Related work · ' + counts.join(' · ')));
      for (const entry of [...theorems, ...examples]) {
        const row = make('div', undefined, 'theorem');
        row.append(make('span', isExample(entry) ? 'CHECKED EXAMPLE' : 'CHECKED THEOREM', 'theorem-status verified'),
          make('strong', entry.name), make('p', entry.summary));
        const links = make('div', undefined, 'task-links');
        const src = make('a', 'Pinned Lean source ↗');
        src.href = leanURL(entry);
        const run = make('a', 'Verification run ↗');
        run.href = repo + '/actions/runs/' + entry.ciRun;
        links.append(src, run);
        row.append(links);
        panel.append(row);
      }
      return panel;
    }
    for (const f of [...new Set(tasks.map(t => t.family))]) {
      const option = make('option', f);
      option.value = f;
      family.append(option);
    }
    const reset = () => { search.value = ''; family.value = 'all'; difficulty.value = 'all'; };
    const taskText = t => [t.id, t.title, t.family, t.declaration, t.description, t.statement,
      t.difficulty].join(' ').toLowerCase();
    function render() {
      const term = search.value.trim().toLowerCase();
      const idQuery = /^a\d{3}$/.test(term);
      const selected = tasks.filter(t =>
        (family.value === 'all' || t.family === family.value) &&
        (difficulty.value === 'all' || t.difficulty === difficulty.value) &&
        (idQuery ? t.id.toLowerCase() === term : taskText(t).includes(term) ||
          related.get(t.id).some(e => e.name.toLowerCase().includes(term))));
      count.textContent = selected.length + ' of ' + tasks.length + ' seed tasks';
      results.replaceChildren();
      if (!selected.length) {
        results.append(make('p','No matching tasks. Try another search or clear all filters.'));
        return;
      }
      for (const t of selected) {
        const item = make('article',undefined,'seed-task');
        item.id = t.id;
        item.tabIndex = -1;
        const head = make('div',undefined,'seed-task-head');
        head.append(make('span',t.id,'task-id'),make('span',t.family,'tag'),
          make('span',t.difficulty.toUpperCase(),'phase'),make('span','SEED','theorem-status discovered'));
        item.append(head,make('h2',t.title),make('code',t.declaration,'declaration-name'),
          make('p',t.description));
        const source = sources.get(t.declaration);
        const checked = source?.kind === 'def' && source.status === 'kernel-checked-definition';
        const sourceStatus = make('p',checked ?
          'Kernel-checked definition · check current work against the original target' :
          source?.kind === 'def' ? 'Definition in source without a matching verification receipt · check current work' :
          'Definition not confirmed by this inventory · check current work','small');
        item.append(sourceStatus);
        const details = make('details');
        details.append(make('summary','Original target and acceptance criteria'));
        details.append(make('h3','Statement'),make('p',t.statement),make('h3','Acceptance gates'));
        const list = make('ul');
        for (const step of t.acceptance) list.append(make('li',step));
        details.append(list);
        if (t.dependencies.length) {
          const deps = make('div',undefined,'task-dependencies');
          deps.append(make('span','Related tasks: '));
          for (const id of t.dependencies) {
            const link = make('a',id);
            link.href = '#' + id;
            link.addEventListener('click', e => {
              e.preventDefault(); reset(); render(); location.hash = id;
              const target = document.getElementById(id);
              target?.scrollIntoView({block:'start'});
              target?.focus({preventScroll:true});
              const targetDetails = target?.querySelector?.('details');
              if (targetDetails) targetDetails.open = true;
            });
            deps.append(link);
          }
          details.append(deps);
        }
        item.append(details);
        const proofs = related.get(t.id);
        if (proofs.length) {
          const panel = proofDetails(proofs);
          panel.open = !taskText(t).includes(term);
          item.append(panel);
        }
        const links = make('div',undefined,'task-links');
        const src = make('a','Lean definition ↗');
        src.href = source ? leanURL(source)
          : repo + '/blob/main/' + t.module.replaceAll('.','/') + '.lean';
        const guide = make('a','Contribution guide ↗');
        guide.href = repo + '/blob/main/CONTRIBUTING.md';
        const issues = make('a','Search issues ↗');
        issues.href = repo + '/issues?q=' + encodeURIComponent(t.id);
        const pulls = make('a','Search PRs ↗');
        pulls.href = repo + '/pulls?q=' + encodeURIComponent(t.id);
        links.append(src,guide,issues,pulls);
        if (checked) {
          const evidence = make('a','Definition audit ↗');
          evidence.href = repo + '/actions/runs/' + source.ciRun;
          links.append(evidence);
        }
        const catalogLink = make('a', t.id + ' in catalog →');
        catalogLink.href = '../?q=' + encodeURIComponent(t.id) + '#catalog';
        links.append(catalogLink);
        item.append(links);
        results.append(item);
      }
    }
    search.addEventListener('input',render);
    search.addEventListener('keydown', e => { if (e.key === 'Escape') { reset();render(); } });
    family.addEventListener('change',render);
    difficulty.addEventListener('change',render);
    clear.addEventListener('click',() => { reset();render();search.focus(); });
    for (const jump of document.querySelectorAll?.('[data-task-jump]') || []) {
      jump.addEventListener('click', e => {
        e.preventDefault();
        const id = jump.getAttribute('href').slice(1);
        reset(); render(); location.hash = id;
        const target = document.getElementById(id);
        target?.scrollIntoView({block:'start'}); target?.focus({preventScroll:true});
        const details = target?.querySelector?.('details'); if (details) details.open = true;
      });
    }
    render();
    if (location.hash) document.getElementById(location.hash.slice(1))?.scrollIntoView({block:'start'});
  } catch (e) {
    count.textContent = 'Tasks could not be loaded.';
    const link = make('a','Open task manifest ↗');
    link.href = taskURL;
    results.append(link);
  }
})();
