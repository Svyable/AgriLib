/* SPDX-License-Identifier: 0BSD */
(() => {
  const stock = document.getElementById('stock');
  const fmt = n => Number(n.toFixed(2)).toString();
  function update() {
    const supply = Number(stock.value);
    const deficit = Math.max(0, 2 - supply);
    document.getElementById('stock-value').value = fmt(supply);
    document.getElementById('shortage').textContent = fmt(deficit);
    document.getElementById('cost').textContent = fmt(4 * deficit);
    document.getElementById('meter-fill').style.width = (supply / 4 * 100) + '%';
    const verdict = document.getElementById('verdict');
    verdict.textContent = deficit ? 'Infeasible without added supply' : 'Minimum requirements physically feasible';
    verdict.classList.toggle('ok', deficit === 0);
    const x = 42 + 274 * supply / 4;
    const y = 136 - 108 * (4 * deficit) / 8;
    const guide = document.getElementById('plot-guide');
    const point = document.getElementById('plot-point');
    const label = document.getElementById('plot-label');
    guide.setAttribute('d', 'M' + x + ' ' + y + 'V136');
    point.setAttribute('cx', x);
    point.setAttribute('cy', y);
    label.setAttribute('x', supply > 3.4 ? x - 15 : x + 12);
    label.setAttribute('y', Math.max(17, y - 8));
    label.textContent = fmt(4 * deficit);
  }
  stock.addEventListener('input', update);
  update();
})();

/* Names, statements and verification evidence share a versioned manifest. */
(async () => {
  const byId = id => document.getElementById(id);
  const receipt = byId('proof-receipt');
  const query = byId('theorem-search');
  const family = byId('theorem-family');
  const role = byId('theorem-role');
  const results = byId('catalog-results');
  const count = byId('catalog-count');
  const more = byId('catalog-more');
  const repo = 'https://github.com/Svyable/AgriLib';
  const catalogURL = document.currentScript?.dataset?.catalog || 'catalog.json';
  const make = (tag, value, cls) => {
    const el = document.createElement(tag);
    if (value !== undefined) el.textContent = value;
    if (cls) el.className = cls;
    return el;
  };
  const link = (label, url) => {
    const el = make('a', label);
    el.href = url;
    return el;
  };
  const run = id => repo + '/actions/runs/' + id;
  const params = new URLSearchParams(location.search);
  query.value = params.get('q') || '';
  try {
    const response = await fetch(catalogURL);
    if (!response.ok) throw Error('catalog unavailable');
    const data = await response.json();
    const entries = data.entries;
    for (const [id, name] of [['result-total','source-theorem'],['example-total','regression-theorem'],
                              ['definition-total','definition']]) {
      byId(id).textContent = String(entries.filter(e => e.role === name).length);
    }
    const pinned = entries.filter(e => e.status === 'pinned-proof').length;
    const checked = entries.filter(e => e.status === 'kernel-checked-definition').length;
    receipt.replaceChildren();
    receipt.append(make('strong', 'Source inventory ' + data.inventoryCommit.slice(0,12)),
      make('span', pinned + ' matching proofs · ' + checked + ' checked definitions · ' +
        (entries.length - checked - pinned) + ' source only'));
    const replay = data.libraryAudit;
    if (replay) {
      receipt.append(make('strong', 'Full replay · ' + replay.toolchain),
        make('span', replay.matchedCount + ' of ' + replay.auditCount + ' records match current files and imports'),
        make('code', 'SHA-256 ' + replay.sha256));
    }
    for (const proof of data.proofReceipts) {
      const label = ({'starter-nutrition':'Nutrition', irrigation:'Irrigation',
        'lossy-route-inventory':'Lossy routes', library:'Additional proofs from full replay'})[proof.receiptId] || proof.receiptId;
      receipt.append(make('strong', label + ' · ' + proof.proofCommit.slice(0,12)),
        make('span', proof.sourceTheoremCount + ' source theorems · ' + proof.regressionTheoremCount + ' regressions'),
        link('Verification run ↗',run(proof.ciRun)), link('Evidence (JSON)',proof.receiptPath));
    }
    if (data.definitionReceipt) {
      receipt.append(link('Original seed definition checks ↗',run(data.definitionReceipt.ciRun)));
    }
    for (const f of [...new Set(entries.map(e => e.family))].sort()) {
      const option = make('option', f);
      option.value = f;
      family.append(option);
    }
    const index = entries.map(e => ({e, text:[e.name,e.summary,e.family,e.statementExcerpt,e.file,e.status,
      ...e.seedIds].join(' ').toLowerCase()}));
    function card(e) {
      const item = make('article', undefined, 'theorem');
      const proof = e.status === 'pinned-proof';
      const definition = e.status === 'kernel-checked-definition';
      const status = proof ? (e.role === 'regression-theorem' ? 'PINNED REGRESSION PROOF · MATCHED SOURCE' :
        'PINNED PROOF · MATCHED SOURCE') : definition ? 'KERNEL-CHECKED DEFINITION · NOT A THEOREM' :
        'SOURCE ONLY · NO MATCHING RECEIPT';
      item.append(make('span', e.family.toUpperCase(), 'tag'), make('strong', e.name),
        make('span',status,'theorem-status ' + (proof ? 'verified' : definition ? 'definition' : 'discovered')),
        make('p', e.summary));
      const detail = make('details', undefined, 'evidence');
      detail.append(make('summary','Lean source and evidence'), make('pre',e.statementExcerpt),
        make('p','Source excerpt · open the module for imports and section variables.'));
      if (e.axioms) detail.append(make('p','Axioms · ' + (e.axioms.join(', ') || 'none')));
      if (e.libraryReplay) detail.append(link('Full replay ↗', run(replay.ciRun)));
      for (const task of e.seedIds) detail.append(link(task + ' · original question','tasks/#' + task));
      detail.append(link('Link to this entry','./?q=' + encodeURIComponent(e.name) + '#catalog'));
      item.append(detail);
      if (e.file.endsWith('/SoilEstablishment.lean') && e.seedIds.some(id => id==='A007' || id==='A008')) {
        item.append(link('Seed Desk →','seed.html'));
      } else if (e.file.endsWith('/HarvestPlan.lean') || (e.file.endsWith('/YieldResponse.lean') &&
          e.seedIds.some(id=>['A061','A062','A065'].includes(id)))) {
        item.append(link('Yield Desk →','yield.html'));
      } else if (e.file.endsWith('/Reservoir.lean')) {
        item.append(link('Reservoir Desk →','reservoir.html'));
      }
      if (proof || definition) item.append(link('Verification run ↗', run(e.ciRun)));
      item.append(link(proof || definition ? 'Pinned Lean source ↗' : 'Discovered source ↗',
        repo + '/blob/' + e.sourceCommit + '/' + e.file + '#L' + e.line));
      return item;
    }
    let matches, shown;
    function nextPage() {
      const page = matches.slice(shown, shown + 24);
      for (const {e} of page) results.append(card(e));
      shown += page.length;
      more.hidden = shown >= matches.length;
      more.textContent = 'Show more results · ' + (matches.length - shown) + ' remaining';
    }
    function show() {
      const term = query.value.trim().toLowerCase();
      const task = /^a\d{3}$/.test(term);
      matches = index.filter(({e,text}) =>
        (family.value === 'all' || e.family === family.value) &&
        (!role.value || e.role === role.value || e.status === role.value) &&
        (task ? e.seedIds.includes(term.toUpperCase()) : text.includes(term)));
      // Fully qualified names and short names should lead their own search results.
      const rank = e => term && (e.name.toLowerCase() === term || e.name.toLowerCase().endsWith('.' + term))
        ? 0 : e.role === 'source-theorem' ? 1 : e.role === 'definition' ? 2 : 3;
      matches.sort((a,b) => rank(a.e) - rank(b.e));
      count.textContent = matches.length + ' of ' + entries.length + ' declarations';
      shown = 0;
      results.replaceChildren();
      results.scrollTop = 0;
      if (!matches.length) results.append(make('p','No matches. Try a different search or clear the filters.'));
      nextPage();
    }
    query.addEventListener('input',show);
    query.addEventListener('keydown',event => { if (event.key === 'Escape') { query.value = ''; show(); } });
    family.addEventListener('change',show);
    role.addEventListener('change',show);
    more.addEventListener('click',nextPage);
    byId('catalog-clear').addEventListener('click',event => {
      event.preventDefault();
      query.value = '';
      family.value = 'all';
      role.value = '';
      history.replaceState(null,'','./#catalog');
      show();
      query.focus();
    });
    show();
  } catch (e) {
    receipt.textContent = 'Catalog could not load.';
    receipt.append(link(' Open manifest ↗',catalogURL));
    count.textContent = 'Catalog unavailable';
  }
})();
