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
    const sources = new Map(catalog.entries.map(e => [e.name, e]));
    for (const f of [...new Set(tasks.map(t => t.family))]) {
      const option = make('option', f);
      option.value = f;
      family.append(option);
    }
    const reset = () => { search.value = ''; family.value = 'all'; difficulty.value = 'all'; };
    function render() {
      const term = search.value.trim().toLowerCase();
      const selected = tasks.filter(t =>
        (family.value === 'all' || t.family === family.value) &&
        (difficulty.value === 'all' || t.difficulty === difficulty.value) &&
        [t.id,t.title,t.family,t.declaration,t.description,t.statement,t.difficulty].join(' ').toLowerCase().includes(term));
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
          'Kernel-checked definition at pinned source and dependency hashes · proposed target · check current work' :
          source && source.kind === 'def' ? 'Definition present in scanned source · no matching verification receipt · proposed target · check current work' :
          'Definition not confirmed by this inventory · proposed target · check current work','small');
        item.append(sourceStatus);
        const details = make('details');
        details.append(make('summary','Proposed theorem and acceptance criteria'));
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
        const links = make('div',undefined,'task-links');
        const src = make('a','Lean definition ↗');
        src.href = source ? repo + '/blob/' + source.sourceCommit + '/' + source.file + '#L' + source.line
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
