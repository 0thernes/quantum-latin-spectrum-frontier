// SPDX-License-Identifier: Apache-2.0
'use strict';

const TARGETS = [
  ['Palomar.thm_isqls4_impossible', 'LEAN-6K', 'No ISQLS(4) exists over any PositiveDefiniteField', '[propext, Quot.sound]'],
  ['Palomar.thm_z5_covariant_isqls5_classical', 'LEAN-6K', 'Every Z_5-covariant ISQLS(5) over any PositiveDefiniteField (incl. C) collapses strictly to classical |(3(i+j)) mod 5>', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_bjorck_non_cyclotomic', 'LEAN-6K', 'All m >= 1, k >= 1: bjorckC m k == 1 (mod m+1) != 0', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_bjorck_alpha_pow_ne_one', 'LEAN-6K', 'Literal alpha^k != 1 in any ExactScalarRing + Paley Hadamard cancellation & autocorr (p=7..31)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_hadamard_schur_isQLS', 'LEAN-6K', 'Universal Musto-Vicary Hadamard Schur-product Phi(H1, P_pi conj(H2)) -> literal IsQLS', '[propext, Quot.sound]'],
  ['Palomar.thm_dual_punctured_odd_order', 'LEAN-6K', 'Dual-Punctured QLS(2m-1) on C^(m-1) (+) C^m', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_dual_punctured_subspaces_disjoint', 'LEAN-6K', 'Ray disjointness between C^(m-1) (+) 0 and 0 (+) C^m (strict cardinality additivity)', '[propext, Quot.sound]'],
  ['Palomar.thm_group_covariant_mcisqls', 'LEAN-6K', 'Group-Translation Covariant ISQLS(n) reduction', '[propext, Quot.sound]'],
  ['Palomar.thm_mcisqls_direct_product', 'LEAN-6K', 'Unrestricted ISQLS(n) x (ISQLS(m), QLS(m)) -> ISQLS(nm)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_direct_product_maximal', 'LEAN-6K', 'Unrestricted maximal-cardinality IsMCISQLS(n) x (IsMCISQLS(m), IsMCQLS(m)) -> IsMCISQLS(nm)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_real_vecs_complex_sameRay_pm1', 'LEAN-6K', 'Real equal-norm vectors in CP^(n-1): SameRay <-> u = +-v (canonical-sign fidelity bridge)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls7_rational_family', 'LEAN-6K', 'Infinite 1-param rational MCISQLS(7)(p/q) identities', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls11_rational_family', 'LEAN-6K', 'Infinite 1-param rational MCISQLS(11)(p/q) identities', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_bjorck_p23_card_528', 'LEAN-6K', 'QLS(23, 528) deterministic cyclic-Venn (closes all v >= 12)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_bjorck_p11_p19_p31_cyclic_venn', 'LEAN-6K', 'Exact p^2-1 for p in {11, 19, 31} (120, 360, 960) with bounds', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_bjorck_p7_card_41', 'LEAN-6K', 'Exact QLS(7, 41) via Björck C_7 with bounds', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_petrescu_p7_card_45', 'LEAN-6K', 'Exact QLS(7, 45) via Petrescu P_7(0) BH(7,6) over Z[eta_6]', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_golden_poa5_card_20', 'LEAN-6K', 'Golden-Ratio POA(5, 20) over (1/4)Z[sqrt(5)]', '[propext]'],
  ['Palomar.thm_sparse_qls5_card_25', 'LEAN-6K', 'Sparse QLS(5, 25) over (1/(2*sqrt(6)))Z[sqrt(6),sqrt(10)]', '[propext]'],
  ['Palomar.thm_mcisqls_7_half_int', 'LEAN-6K', 'MCISQLS(7) over (1/2)Z (28/28 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_7_quarter_int', 'LEAN-6K', 'MCISQLS(7) at t=3 over (1/4)Z (28/28 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_8_zsqrt2', 'LEAN-6K', 'MCISQLS(8) (0 mod 4) over (1/2)Z[sqrt(2)] (36/36 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_9_f32_golden', 'LEAN-6K', 'MCISQLS(9) (1 mod 4) on F_3^2 over (1/6)Z[sqrt(5)] (45/45)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_11_third_int', 'LEAN-6K', 'MCISQLS(11) over (1/3)Z (66/66 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_11_fifth_int', 'LEAN-6K', 'MCISQLS(11) over (1/5)Z (66/66 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_13_cubic', 'LEAN-6K', 'MCISQLS(13) (1 mod 4) over cyclic cubic (1/52)Z[theta]/(theta^3-11theta^2+31theta-13) (91/91 rays; retires sporadic n=13)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_16_biquad', 'LEAN-6K', 'MCISQLS(16) (0 mod 4) over Z[sqrt(2),sqrt(113)]/(30*sqrt(113)) (136/136 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_17_int', 'LEAN-6K', 'MCISQLS(17) (1 mod 4) over (1/17)Z (153/153 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_19_int', 'LEAN-6K', 'MCISQLS(19) (3 mod 4) over (1/19)Z (190/190 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_mcisqls_23_zsqrt2', 'LEAN-6K', 'MCISQLS(23) (3 mod 4) over (1/23)Z[sqrt(2)] (276/276 rays)', '[propext, Classical.choice, Quot.sound]'],
  ['Palomar.thm_adversarial_boundary_checks', 'LEAN-6K', '8 formal adversarial boundary & tamper refutations (incl. MCISQLS(13, 16))', '[propext, Classical.choice, Quot.sound]']
];

const DAG_NODES = [
  { id: 'Rings', x: 20, y: 115, w: 120, h: 42, deps: [], desc: 'ExactScalarRing, PositiveDefiniteField, ExactField, ZSqrt, ZBiQuad, ZBiQuad2_113, ZCubic13, Zeta6, intCast, ringPow.' },
  { id: 'Definitions', x: 185, y: 45, w: 135, h: 42, deps: ['Rings'], desc: 'Literal IsQLS, IsPOA, IsISQLS, IsMCISQLS, IsMCQLS, IsComplexHadamard, schurQLS, FinAbelianGroup.' },
  { id: 'SortedCert', x: 185, y: 185, w: 135, h: 42, deps: ['Rings'], desc: 'O(N) strictlySorted_pairwise_ne, canonSignInt, zsqrtCanonFlat, zbiquad2_113CanonFlat, zcubic13CanonFlat.' },
  { id: 'TheoremsGeneral', x: 370, y: 30, w: 165, h: 42, deps: ['Definitions'], desc: '12 general theorems: ISQLS(4), Z_5-covariant ISQLS(5) complex rigidity, Björck alpha^k!=1, Hadamard Schur, Dual-Punctured, Direct Product (IsMCISQLS), CP^(n-1) SameRay.' },
  { id: 'WitnessesBjorck', x: 370, y: 105, w: 165, h: 42, deps: ['SortedCert'], desc: 'Paley autocorr (p=7..31), QLS(23,528), QLS(11,120), QLS(19,360), QLS(31,960), QLS(7,41), Petrescu QLS(7,45).' },
  { id: 'WitnessesOrder5', x: 370, y: 175, w: 165, h: 42, deps: ['SortedCert'], desc: 'Golden-Ratio POA(5, 20) over Z[sqrt(5)]/4 and Sparse QLS(5, 25) over Z[sqrt(6),sqrt(10)]/(2*sqrt(6)).' },
  { id: 'WitnessesMCISQLS', x: 370, y: 240, w: 165, h: 42, deps: ['SortedCert'], desc: 'All 11 exact witnesses across 9 orders: MCISQLS(7, 8, 9, 11, 13, 16, 17, 19, 23) covering 0, 1, 3 (mod 4).' },
  { id: 'NonVacuity', x: 585, y: 75, w: 145, h: 42, deps: ['TheoremsGeneral', 'WitnessesBjorck', 'WitnessesOrder5', 'WitnessesMCISQLS'], desc: '9 non-vacuity witnesses incl. RatQ : ExactField, classicalQLS2, classicalPOA2, classicalISQLS3, z3Group, covCoreZ5.' },
  { id: 'AdversarialTests', x: 585, y: 175, w: 145, h: 42, deps: ['NonVacuity'], desc: '8 formal boundary & tamper refutations (p=3 sharp bound + tampered MCISQLS(7,8,13,16), POA(5), Petrescu, C_23 id perm).' },
  { id: 'PalomarSolution', x: 770, y: 120, w: 135, h: 42, deps: ['NonVacuity', 'AdversarialTests'], desc: '31 Palomar targets checked by 6 independent kernels (lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron).' }
];

const ENGINES = [
  ['Lean 4.35.0 (6 kernels)', 'Formal Proof Trust Base', '31 Palomar targets, 9 non-vacuity (incl. Q), 8 adversarial (48 decls)', 'PASS (0 sorry)'],
  ['x86-64 NASM Assembly', 'Exact Native Kernel', '128-bit hardware dot product + MCISQLS(7,11,17,19)', 'PASS'],
  ['ISO C11 + Fuzz + CBMC', 'Exact Verifier + BMC', 'Björck, Petrescu, POA(5), QLS(5,25), 72/72 mutants, CBMC overflow-free', 'PASS (0 warns)'],
  ['C++20 (-Werror)', 'Exact Template Rings', 'Z[sqrt(2)], Z[sqrt(5)], MCISQLS(7..19), Björck', 'PASS (0 warns)'],
  ['Rust (forbid unsafe)', 'Zero-Dep Safe Verifier', 'Björck p <= 47, MCISQLS(7..19), rational families', 'PASS (clippy clean)'],
  ['Zig', 'Zero-Dep Native Verifier', 'Björck p <= 47, MCISQLS(7..19)', 'PASS'],
  ['Eshkol', 'Exact Algebraic + Tangent', 'MCISQLS(7,11), 1681-pt curves, p=23 mod inv.', 'ESHKOL-PASS'],
  ['Python Fraction + SymPy', 'Zero-Float Exact Oracle', '101/101 spectrum recipes (Q(i,√2,√3,√5)+POA(6,28)), 11 MCISQLS (9 orders), 12/12 mutants', 'PASS'],
  ['Moonlab WASM (3-qubit)', 'Classical State-Vector Sim.', 'MCISQLS(8) + 64-op UEB + 500 entangling circuits', 'PASS (<=1.3e-15)'],
  ['QGTL diffgeo', 'Classical Fubini-Study', '36-ray CP^7 geometry + g_tt(t) curve (err 1.29e-8)', 'PASS'],
  ['QRNG C11 Mixer', 'Classical Deterministic KAT', 'Bit-exact C11 / JS-BigInt stream parity', 'PASS']
];

function renderRows(tbodyId, rows) {
  const tbody = document.getElementById(tbodyId);
  if (!tbody) return;
  for (const cols of rows) {
    const tr = document.createElement('tr');
    for (const txt of cols) {
      const td = document.createElement('td');
      td.textContent = txt;
      tr.appendChild(td);
    }
    tbody.appendChild(tr);
  }
}

function setupDag() {
  const svg = document.getElementById('dag-svg');
  const controls = document.getElementById('dag-controls');
  const detail = document.getElementById('dag-detail');
  if (!svg || !controls || !detail) return;
  const NS = 'http://www.w3.org/2000/svg';
  const nodeMap = new Map(DAG_NODES.map(n => [n.id, n]));

  function getAncestors(id, acc = new Set()) {
    const n = nodeMap.get(id);
    if (!n) return acc;
    for (const d of n.deps) {
      if (!acc.has(d)) {
        acc.add(d);
        getAncestors(d, acc);
      }
    }
    return acc;
  }

  // Draw edges
  const edgeEls = [];
  for (const n of DAG_NODES) {
    for (const depId of n.deps) {
      const src = nodeMap.get(depId);
      if (!src) continue;
      const path = document.createElementNS(NS, 'path');
      const x1 = src.x + src.w;
      const y1 = src.y + src.h / 2;
      const x2 = n.x;
      const y2 = n.y + n.h / 2;
      const mx = (x1 + x2) / 2;
      path.setAttribute('d', `M ${x1} ${y1} C ${mx} ${y1}, ${mx} ${y2}, ${x2} ${y2}`);
      path.setAttribute('class', 'dag-edge');
      svg.appendChild(path);
      edgeEls.push({ el: path, from: depId, to: n.id });
    }
  }

  // Draw nodes + accessible buttons
  const nodeEls = new Map();
  const btnEls = new Map();

  function selectNode(id) {
    const n = nodeMap.get(id);
    if (!n) return;
    const ancestors = getAncestors(id);
    for (const [k, g] of nodeEls.entries()) {
      g.classList.toggle('selected', k === id);
      g.classList.toggle('dep', ancestors.has(k));
    }
    for (const [k, b] of btnEls.entries()) {
      b.setAttribute('aria-pressed', String(k === id));
    }
    for (const e of edgeEls) {
      const isActive = (e.to === id || ancestors.has(e.to)) && ancestors.has(e.from);
      e.el.classList.toggle('active', isActive);
    }
    const depList = n.deps.length ? n.deps.join(', ') : 'none (root zero-Mathlib module)';
    detail.textContent = `Module QlsFrontier/${n.id}.lean | Direct imports: ${depList} | Exports: ${n.desc}`;
  }

  for (const n of DAG_NODES) {
    const g = document.createElementNS(NS, 'g');
    g.setAttribute('class', 'dag-node');
    const rect = document.createElementNS(NS, 'rect');
    rect.setAttribute('x', String(n.x));
    rect.setAttribute('y', String(n.y));
    rect.setAttribute('width', String(n.w));
    rect.setAttribute('height', String(n.h));
    const text = document.createElementNS(NS, 'text');
    text.setAttribute('x', String(n.x + n.w / 2));
    text.setAttribute('y', String(n.y + n.h / 2 + 4));
    text.setAttribute('text-anchor', 'middle');
    text.textContent = n.id;
    g.appendChild(rect);
    g.appendChild(text);
    g.addEventListener('click', () => selectNode(n.id));
    svg.appendChild(g);
    nodeEls.set(n.id, g);

    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'dag-btn';
    btn.textContent = n.id;
    btn.setAttribute('aria-pressed', 'false');
    btn.addEventListener('click', () => selectNode(n.id));
    controls.appendChild(btn);
    btnEls.set(n.id, btn);
  }
  selectNode('PalomarSolution');
}

function setupTabs() {
  const tabs = Array.from(document.querySelectorAll('[role="tab"]'));
  const live = document.getElementById('live-status');
  function activate(tab) {
    for (const t of tabs) {
      const active = t === tab;
      t.setAttribute('aria-selected', String(active));
      t.setAttribute('tabindex', active ? '0' : '-1');
      const panel = document.getElementById(t.getAttribute('aria-controls'));
      if (panel) panel.hidden = !active;
    }
    if (live) live.textContent = `Selected tab: ${tab.textContent}`;
  }
  tabs.forEach((tab, idx) => {
    tab.addEventListener('click', () => activate(tab));
    tab.addEventListener('keydown', (e) => {
      if (e.key === 'ArrowRight') { const n = tabs[(idx + 1) % tabs.length]; activate(n); n.focus(); }
      else if (e.key === 'ArrowLeft') { const p = tabs[(idx - 1 + tabs.length) % tabs.length]; activate(p); p.focus(); }
      else if (e.key === 'Home') { activate(tabs[0]); tabs[0].focus(); }
      else if (e.key === 'End') { activate(tabs[tabs.length - 1]); tabs[tabs.length - 1].focus(); }
    });
  });
}

function mc7ExactRational(p, q) {
  const a = 2 * q * (p - q);
  const b = 2 * q * (p + 3 * q);
  const c = p * p - q * q;
  const D = p * p + 7 * q * q;
  const normDiff = 3 * a * a + b * b + c * c - D * D;
  const orthoVal = b * c - a * (b + c) - a * a;
  return { a, b, c, D, normDiff, orthoVal };
}

function gttMc7(t) {
  const D = t * t + 7;
  const D2 = D * D;
  const ap = (2 * D - 4 * t * (t - 1)) / D2;
  const bp = (2 * D - 4 * t * (t + 3)) / D2;
  const cp = (2 * t * D - 2 * t * (t * t - 1)) / D2;
  return 3 * ap * ap + bp * bp + cp * cp;
}

function setupExplorer() {
  const slider = document.getElementById('t-slider');
  const tVal = document.getElementById('t-val');
  const readout = document.getElementById('mc7-readout');
  const canvas = document.getElementById('mc7-canvas');
  if (!slider || !canvas) return;
  const ctx = canvas.getContext('2d');

  function update() {
    const t = parseFloat(slider.value);
    const q = 4;
    const p = Math.round(t * q);
    tVal.textContent = `${t.toFixed(2)} (${p}/${q})`;
    const r = mc7ExactRational(p, q);
    const gtt = gttMc7(t);
    readout.textContent =
      `Exact integers (p=${p}, q=${q}): (a,b,c,D) = (${r.a}, ${r.b}, ${r.c}, ${r.D}) | ` +
      `3a²+b²+c²-D² = ${r.normDiff} | bc-a(b+c)-a² = ${r.orthoVal} | g_tt(t) = ${gtt.toFixed(6)}`;

    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.strokeStyle = '#cbd5e1';
    ctx.strokeRect(42, 16, 460, 190);
    const gMax = 0.56;
    ctx.beginPath();
    ctx.strokeStyle = '#0072B2';
    ctx.lineWidth = 2.5;
    for (let i = 0; i <= 200; i++) {
      const x = -5 + (10 * i) / 200;
      const y = gttMc7(x);
      const px = 42 + ((x + 5) / 10) * 460;
      const py = 206 - (y / gMax) * 185;
      if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    }
    ctx.stroke();

    const curX = 42 + ((t + 5) / 10) * 460;
    const curY = 206 - (gtt / gMax) * 185;
    ctx.fillStyle = '#D55E00';
    ctx.beginPath();
    ctx.arc(curX, curY, 6, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = '#0f172a';
    ctx.font = '12px sans-serif';
    ctx.fillText('Fubini-Study Metric g_tt(t) on MCISQLS(7)(t)', 52, 34);
  }
  slider.addEventListener('input', update);
  update();
}

document.addEventListener('DOMContentLoaded', () => {
  renderRows('blueprint-tbody', TARGETS);
  renderRows('engines-tbody', ENGINES);
  setupDag();
  setupTabs();
  setupExplorer();
});
