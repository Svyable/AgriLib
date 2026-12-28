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
  }
  stock.addEventListener('input', update);
  update();
})();
