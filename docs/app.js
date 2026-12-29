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

/* Search exact declaration names and summaries from a pinned source inventory. */
(async () => {
  const receipt = document.getElementById('proof-receipt');
  const query = document.getElementById('theorem-search');
  const family = document.getElementById('theorem-family');
  const results = document.getElementById('catalog-results');
  const count = document.getElementById('catalog-count');
  const repo = 'https://github.com/Svyable/AgriLib';
  const catalogURL = document.currentScript?.dataset?.catalog || 'catalog.json';
  const make = (tag, value, cls) => {
    const el = document.createElement(tag);
    if (value !== undefined) el.textContent = value;
    if (cls) el.className = cls;
    return el;
  };
  try {
    const response = await fetch(catalogURL);
    if (!response.ok) throw new Error('catalog unavailable');
    const data = await response.json();
    receipt.replaceChildren();
    const matched = data.entries.filter(e => e.status === 'pinned-proof').length;
    const batches = data.proofReceipts || [{...data.proofReceipt, receiptId:'starter-nutrition',
      receiptPath:'proof-receipts.json', matchedCount:matched}];
    receipt.append(make('strong', 'Pinned proof receipts'),
      make('span', matched + ' matching theorem declarations · current inventory ' + data.inventoryCommit.slice(0, 12)));
    for (const proof of batches) {
      const label = proof.receiptId === 'starter-nutrition' ? 'Starter nutrition' : proof.receiptId;
      receipt.append(make('strong', label), make('code', proof.proofCommit.slice(0, 12)),
        make('span', (proof.namedAuditCount || proof.auditCount) + ' named standard-only audits · independent kernel replay'));
      if (proof.sourceTheoremCount !== undefined) {
        receipt.append(make('span', proof.sourceTheoremCount + ' source theorems · ' +
          proof.regressionTheoremCount + ' regression/control theorems matched'));
      }
      if (proof.dependencyPinsMatch === false) receipt.append(make('span', 'Dependency pins stale · no current proof matches'));
      const ci = make('a', 'View exact CI ↗');
      ci.setAttribute('aria-label','View exact Lean proof CI run on GitHub for ' + label);
      ci.href = repo + '/actions/runs/' + proof.ciRun;
      const raw = make('a','Pinned receipt ↗');
      raw.href = proof.receiptPath;
      receipt.append(ci, raw);
    }
    for (const f of [...new Set(data.entries.map(e => e.family))]) {
      if (![...family.options].some(o => o.value === f)) {
        const option = make('option', f);
        option.value = f;
        family.append(option);
      }
    }
    const checkedCount = data.entries.filter(e => e.status === 'kernel-checked-definition').length;
    if (data.definitionReceipt) {
      receipt.append(make('span', checkedCount + ' of ' + data.definitionReceipt.auditCount +
        ' definition receipts match exact source and dependency pins · follow-up targets are separate'));
      const definitionCI = make('a','Definition verification CI ↗');
      definitionCI.href = repo + '/actions/runs/' + data.definitionReceipt.ciRun;
      receipt.append(definitionCI);
    }
    const manifest = make('a', 'Source manifest ↗');
    manifest.href = catalogURL;
    receipt.append(manifest);
    const show = () => {
      const term = query.value.trim().toLowerCase();
      const selected = family.value;
      const matches = data.entries.filter(e =>
        (selected === 'all' || e.family === selected) &&
        (e.name + ' ' + e.summary + ' ' + e.family + ' ' + e.statementExcerpt + ' ' + e.status).toLowerCase().includes(term)
      );
      count.textContent = matches.length + ' of ' + data.entries.length + ' declarations';
      results.replaceChildren();
      if (!matches.length) {
        results.append(make('p', 'No matching declarations. Try a different search or family.'));
      }
      for (const e of matches) {
        const item = make('article', undefined, 'theorem');
        const pinned = e.status === 'pinned-proof';
        const checked = e.status === 'kernel-checked-definition';
        item.append(make('span', e.family.toUpperCase(), 'tag'), make('strong', e.name),
          make('span', pinned ? (e.role === 'regression-theorem' ? 'PINNED REGRESSION PROOF · MATCHED SOURCE' : 'PINNED PROOF · MATCHED SOURCE') : checked ? 'KERNEL-CHECKED DEFINITION · NOT A THEOREM' : 'SOURCE ONLY · NO MATCHING RECEIPT',
            'theorem-status ' + (pinned ? 'verified' : checked ? 'definition' : 'discovered')),
          make('p', e.summary));
        const link = make('a', pinned || checked ? 'Pinned Lean source ↗' : 'Discovered source ↗');
        link.href = repo + '/blob/' + e.sourceCommit + '/' + e.file + '#L' + e.line;
        if (pinned) {
          const proofLink = make('a','Exact proof run ↗');
          proofLink.href = repo + '/actions/runs/' + e.ciRun;
          item.append(proofLink);
        }
        item.append(link);
        results.append(item);
      }
    };
    query.addEventListener('input', show);
    query.addEventListener('keydown', event => { if (event.key === 'Escape') { query.value = ''; show(); } });
    family.addEventListener('change', show);
    show();
  } catch (e) {
    receipt.textContent = 'Catalog could not load. Open the source manifest directly.';
    const link = make('a', ' Open manifest ↗');
    link.href = catalogURL;
    receipt.append(link);
    count.textContent = 'Catalog unavailable';
  }
})();
