// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Stage 1 of the Tsotchke Quantum Stack Demonstration:
// 3-Qubit (d = 8) Moonlab Classical State-Vector Simulation of MCISQLS(8)
// and its Musto-Vicary 64-Operator Unitary Error Basis (UEB).
//
// HONEST LABELLING:
//   * Moonlab (tsotchke/moonlab v1.2.1, vendored prebuilt WASM, MIT) is used here
//     as a CLASSICAL STATE-VECTOR SIMULATOR on the CPU under Node.js.
//     No quantum hardware is involved, and this simulation is NOT part of the Lean 4
//     formal proof trust base.
//   * The pseudo-random states come from a deterministic integer counter-mode stream
//     built on the three integer mixers of tsotchke/quantum_rng ("quantum-inspired"
//     mixers; ordinary deterministic 64-bit arithmetic, NOT quantum randomness).
//
// Run:  node stack/qls_moonlab.cjs
'use strict';
const path = require('node:path');
const fs = require('node:fs');

const ROOT = path.join(__dirname, '..');
const MOONLAB_JS = path.join(ROOT, 'third_party', 'moonlab', 'moonlab.js');
const EXACT_JSON = path.join(ROOT, 'data', 'exact_witnesses.json');
const TOL = 1e-12;
const N_STATES = 500;

// Deterministic integer mixer stream (JS BigInt twin of stack/qls_qrng.c, MIT Tsotchke)
const MASK = (1n << 64n) - 1n;
const QRNG_FINE_STRUCTURE = 0x7297352743776A1Bn;
const QRNG_PLANCK = 0x6955927086495225n;
const QRNG_GOLDEN_RATIO = 0x9E3779B97F4A7C15n;
const QRNG_SQRT2 = 0x6A09E667F3BCC908n;
const QRNG_HEISENBERG = 0xC13FA9A902A6328Fn;
const QRNG_SCHRODINGER = 0x91E10DA5C79E7B1Dn;
const QRNG_PAULI_X = 0x4C957F2D8A1E6B3Cn;
const QRNG_PAULI_Y = 0xD3E99E3B6C1A4F78n;
const QRNG_PAULI_Z = 0x8F142FC07892A5B6n;

function splitmix64(x) {
  x ^= x >> 30n;
  x = (x * 0xbf58476d1ce4e5b9n) & MASK;
  x ^= x >> 27n;
  x = (x * 0x94d049bb133111ebn) & MASK;
  x ^= x >> 31n;
  x = (x * QRNG_HEISENBERG) & MASK;
  x ^= x >> 29n;
  return x;
}
function hadamardMix(x) {
  x = splitmix64(x);
  x ^= (QRNG_PAULI_X * (x >> 12n)) & MASK;
  x = (x * QRNG_FINE_STRUCTURE) & MASK;
  x ^= (QRNG_PAULI_Y * (x >> 25n)) & MASK;
  x = (x * QRNG_PLANCK) & MASK;
  x ^= (QRNG_PAULI_Z * (x >> 27n)) & MASK;
  x = (x * QRNG_SCHRODINGER) & MASK;
  x ^= x >> 13n;
  return x;
}
function absorbSeed(bytes) {
  const len = BigInt(bytes.length);
  let h = QRNG_SQRT2 ^ splitmix64((len + QRNG_GOLDEN_RATIO) & MASK);
  for (const b of bytes) {
    h ^= (BigInt(b) + QRNG_GOLDEN_RATIO + ((h << 6n) & MASK) + (h >> 2n)) & MASK;
    h = hadamardMix(h);
  }
  return h ^ splitmix64(len);
}
function le64(seed) {
  const out = [];
  let s = BigInt(seed) & MASK;
  for (let i = 0; i < 8; i++) { out.push(Number(s & 0xFFn)); s >>= 8n; }
  return out;
}
class CounterStream {
  constructor(seed) { this.S = absorbSeed(le64(seed)); this.i = 0n; }
  next() {
    this.i += 1n;
    return hadamardMix((this.S + this.i * QRNG_GOLDEN_RATIO) & MASK);
  }
  unit() { return Number(this.next() >> 11n) / 9007199254740992; }
  signed() { return 2 * this.unit() - 1; }
}
const hex16 = (x) => x.toString(16).padStart(16, '0');

(async () => {
  let failures = 0;
  const check = (name, ok, detail) => {
    if (!ok) failures++;
    console.log(`[moonlab] ${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? ' (' + detail + ')' : ''}`);
    return ok;
  };

  console.log('[moonlab] Moonlab WASM classical 3-qubit state-vector simulation (NO quantum hardware; outside Lean proof base).');
  const ew = JSON.parse(fs.readFileSync(EXACT_JSON, 'utf8'));
  const M8_raw = ew.mcisqls.n8_zsqrt2.zsqrt2_div2;
  const SQRT2 = Math.SQRT2;
  // Build full 8x8x8 MCISQLS(8) state table Q[i][j][k] in R^8 = (C^2)^{\otimes 3}
  const Q = Array.from({ length: 8 }, (_, i) =>
    Array.from({ length: 8 }, (_, j) => {
      const vec = new Float64Array(8);
      if (i === j) {
        vec[i] = 1.0;
      } else {
        const d = (j - i + 8) % 8;
        for (let k = 0; k < 8; k++) {
          const r = (k - i + 8) % 8;
          if (r !== 0) {
            const [a, b] = M8_raw[d - 1][r - 1];
            vec[k] = (a + b * SQRT2) / 2.0;
          }
        }
      }
      return vec;
    })
  );

  // Initialize Moonlab WASM 3-qubit simulator
  const factory = require(MOONLAB_JS);
  const M = await factory({});
  const STATE_BYTES = 256;
  function newState3() {
    const p = M._malloc(STATE_BYTES);
    M.HEAPU8.fill(0, p, p + STATE_BYTES);
    const rc = M._quantum_state_init(p, 3);
    if (rc !== 0) throw new Error('quantum_state_init(3) rc=' + rc);
    return p;
  }
  const dimOf = (p) => M.HEAPU32[(p + 4) >> 2];
  const ampPtr = (p) => M.HEAPU32[(p + 8) >> 2];
  function writeAmps8(p, amps) {
    const a = ampPtr(p) >> 3;
    for (let k = 0; k < 8; k++) {
      M.HEAPF64[a + 2 * k] = amps[k][0];
      M.HEAPF64[a + 2 * k + 1] = amps[k][1];
    }
  }
  function normalise(p) {
    const rc = M._quantum_state_normalize(p);
    if (rc !== 0) throw new Error('quantum_state_normalize rc=' + rc);
  }
  function overlap2(pa, pb) {
    const a = ampPtr(pa) >> 3, b = ampPtr(pb) >> 3;
    let re = 0, im = 0;
    for (let k = 0; k < 8; k++) {
      const ar = M.HEAPF64[a + 2 * k], ai = M.HEAPF64[a + 2 * k + 1];
      const br = M.HEAPF64[b + 2 * k], bi = M.HEAPF64[b + 2 * k + 1];
      re += ar * br + ai * bi;
      im += ar * bi - ai * br;
    }
    return re * re + im * im;
  }

  // Load all 64 cells of MCISQLS(8) as 3-qubit states in Moonlab!
  const states = Array.from({ length: 8 }, (_, i) =>
    Array.from({ length: 8 }, (_, j) => {
      const p = newState3();
      writeAmps8(p, Array.from(Q[i][j], (x) => [x, 0.0]));
      normalise(p);
      return p;
    })
  );
  check('Moonlab 3-qubit state dimension is 8 for all 64 cells', states.every((row) => row.every((p) => dimOf(p) === 8)));

  // 1. Verify row/col orthonormality, symmetry, idempotence, and 36 distinct rays in Moonlab
  let maxOrthoErr = 0, maxSymErr = 0, maxIdempErr = 0;
  for (let i = 0; i < 8; i++) {
    for (let j1 = 0; j1 < 8; j1++) {
      for (let j2 = 0; j2 < 8; j2++) {
        const tgt = j1 === j2 ? 1.0 : 0.0;
        maxOrthoErr = Math.max(maxOrthoErr, Math.abs(overlap2(states[i][j1], states[i][j2]) - tgt));
        maxOrthoErr = Math.max(maxOrthoErr, Math.abs(overlap2(states[j1][i], states[j2][i]) - tgt));
      }
      maxSymErr = Math.max(maxSymErr, Math.abs(overlap2(states[i][j1], states[j1][i]) - 1.0));
    }
    const eState = newState3();
    writeAmps8(eState, Array.from({ length: 8 }, (_, k) => [k === i ? 1.0 : 0.0, 0.0]));
    maxIdempErr = Math.max(maxIdempErr, Math.abs(overlap2(states[i][i], eState) - 1.0));
  }
  check('MCISQLS(8) 3-qubit row & column orthonormality in Moonlab', maxOrthoErr < TOL, `max err = ${maxOrthoErr.toExponential(2)}`);
  check('MCISQLS(8) projective symmetry |<Q_ij|Q_ji>|^2 = 1', maxSymErr < TOL, `max err = ${maxSymErr.toExponential(2)}`);
  check('MCISQLS(8) idempotence Q_ii = |i>', maxIdempErr < TOL, `max err = ${maxIdempErr.toExponential(2)}`);

  // Count distinct upper-triangular rays inside Moonlab
  const upper = [];
  for (let i = 0; i < 8; i++) for (let j = i; j < 8; j++) upper.push(states[i][j]);
  let maxDistinctOv = 0;
  for (let a = 0; a < upper.length; a++) {
    for (let b = a + 1; b < upper.length; b++) {
      maxDistinctOv = Math.max(maxDistinctOv, overlap2(upper[a], upper[b]));
    }
  }
  check('MCISQLS(8) attains maximal 36/36 distinct 3-qubit rays', upper.length === 36 && maxDistinctOv < 1.0 - 1e-3,
    `36 rays, max pairwise |<u|v>|^2 = ${maxDistinctOv.toFixed(6)}`);

  // 2. Construct Musto-Vicary 64-operator 3-qubit Unitary Error Basis U_{i,j} = sum_k |Q_{i,k}><k| * H_{j,k}
  //    Wait: Musto-Vicary (2016) Theorem 16: given QLS(d) Q_{i,k} and a Hadamard matrix H_{j,k} (here H_8 = H^{\otimes 3}!),
  //    U_{i, j} = sum_{k=0}^{7} H_{j, k} |Q_{i, k}><k|  (64 unitary 8x8 matrices!)
  //    Verify exact unitarity U_{i,j}^\dagger U_{i,j} = I_8 AND Hilbert-Schmidt orthogonality Tr(U_a^\dagger U_b)/8 = delta_{ab}!
  const H8 = Array.from({ length: 8 }, (_, j) =>
    Array.from({ length: 8 }, (_, k) => {
      let bits = j & k, pop = 0;
      while (bits) { pop += bits & 1; bits >>= 1; }
      return (pop & 1) ? -1.0 : 1.0;
    })
  );
  const UEB = [];
  for (let i = 0; i < 8; i++) {
    for (let j = 0; j < 8; j++) {
      // 8x8 real matrix: col k is H8[j][k] * Q[i][k]
      const U = Array.from({ length: 8 }, () => new Float64Array(8));
      for (let k = 0; k < 8; k++) {
        for (let r = 0; r < 8; r++) U[r][k] = H8[j][k] * Q[i][k][r];
      }
      UEB.push(U);
    }
  }
  let maxUebUnitErr = 0, maxUebHsErr = 0;
  for (let a = 0; a < 64; a++) {
    // Check U_a^T U_a = I_8
    for (let c1 = 0; c1 < 8; c1++) {
      for (let c2 = 0; c2 < 8; c2++) {
        let s = 0;
        for (let r = 0; r < 8; r++) s += UEB[a][r][c1] * UEB[a][r][c2];
        maxUebUnitErr = Math.max(maxUebUnitErr, Math.abs(s - (c1 === c2 ? 1.0 : 0.0)));
      }
    }
    // Check Tr(U_a^T U_b)/8 = delta_{a,b}
    for (let b = a; b < 64; b++) {
      let tr = 0;
      for (let r = 0; r < 8; r++)
        for (let c = 0; c < 8; c++) tr += UEB[a][r][c] * UEB[b][r][c];
      maxUebHsErr = Math.max(maxUebHsErr, Math.abs(tr / 8.0 - (a === b ? 1.0 : 0.0)));
    }
  }
  check('Musto-Vicary 64-operator 3-qubit UEB unitarity (all 64 matrices)', maxUebUnitErr < TOL, `max err = ${maxUebUnitErr.toExponential(2)}`);
  check('Musto-Vicary 64-operator 3-qubit UEB Hilbert-Schmidt orthogonality', maxUebHsErr < TOL, `max err = ${maxUebHsErr.toExponential(2)}`);

  // 3. Deterministic counter-mode stream KAT + 3-qubit entangling Moonlab gate-invariance & Born completeness
  const kat = new CounterStream(2026);
  const first5 = Array.from({ length: 5 }, () => hex16(kat.next()));
  function apply3QubitCircuit(p, g) {
    let rc = 0;
    rc |= M._gate_hadamard(p, 0);
    rc |= M._gate_cnot(p, 0, 1);
    rc |= M._gate_cnot(p, 1, 2);
    rc |= M._gate_u3(p, 0, g[0], g[1], g[2]);
    rc |= M._gate_ry(p, 1, g[3]);
    rc |= M._gate_rz(p, 2, g[4]);
    rc |= M._gate_cnot(p, 2, 0);
    if (rc !== 0) throw new Error('3-qubit gate rc=' + rc);
  }

  const stream = new CounterStream(2026);
  const psiRaw = newState3(), psiGate = newState3(), cellGate = newState3();
  let maxBornDev = 0, maxGateDev = 0, maxTeleportErr = 0;
  for (let s = 0; s < N_STATES; s++) {
    const amps = Array.from({ length: 8 }, () => [stream.signed(), stream.signed()]);
    const g = Array.from({ length: 5 }, () => 2 * Math.PI * stream.unit());
    writeAmps8(psiRaw, amps); normalise(psiRaw);
    writeAmps8(psiGate, amps); normalise(psiGate); apply3QubitCircuit(psiGate, g);

    // Check Born completeness across Row (s % 8) and Col ((s + 3) % 8) under entangling 3-qubit gate!
    const rIdx = s % 8;
    let sumBorn = 0;
    for (let j = 0; j < 8; j++) {
      const p0 = overlap2(states[rIdx][j], psiRaw);
      writeAmps8(cellGate, Array.from(Q[rIdx][j], (x) => [x, 0.0]));
      normalise(cellGate);
      apply3QubitCircuit(cellGate, g);
      const pg = overlap2(cellGate, psiGate);
      maxGateDev = Math.max(maxGateDev, Math.abs(pg - p0));
      sumBorn += pg;
    }
    maxBornDev = Math.max(maxBornDev, Math.abs(sumBorn - 1.0));

    // Verify 3-qubit UEB teleportation recovery fidelity: U_a^T (U_a |psi>) == |psi>
    const uIdx = s % 64;
    const U = UEB[uIdx];
    const aPtr = ampPtr(psiRaw) >> 3;
    const psiRe = new Float64Array(8), psiIm = new Float64Array(8);
    for (let k = 0; k < 8; k++) { psiRe[k] = M.HEAPF64[aPtr + 2 * k]; psiIm[k] = M.HEAPF64[aPtr + 2 * k + 1]; }
    const encRe = new Float64Array(8), encIm = new Float64Array(8);
    for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) { encRe[r] += U[r][c] * psiRe[c]; encIm[r] += U[r][c] * psiIm[c]; }
    const decRe = new Float64Array(8), decIm = new Float64Array(8);
    for (let c = 0; c < 8; c++) for (let r = 0; r < 8; r++) { decRe[c] += U[r][c] * encRe[r]; decIm[c] += U[r][c] * encIm[r]; }
    let fidRe = 0, fidIm = 0;
    for (let k = 0; k < 8; k++) { fidRe += psiRe[k] * decRe[k] + psiIm[k] * decIm[k]; fidIm += psiRe[k] * decIm[k] - psiIm[k] * decRe[k]; }
    maxTeleportErr = Math.max(maxTeleportErr, Math.abs(fidRe * fidRe + fidIm * fidIm - 1.0));
  }
  check(`3-qubit entangling circuit unitary invariance (${N_STATES} states)`, maxGateDev < TOL, `max dev = ${maxGateDev.toExponential(2)}`);
  check(`3-qubit Born-rule completeness across MCISQLS(8) bases`, maxBornDev < TOL, `max dev = ${maxBornDev.toExponential(2)}`);
  check(`3-qubit MCISQLS(8)-UEB teleportation recovery fidelity = 1`, maxTeleportErr < TOL, `max |F - 1| = ${maxTeleportErr.toExponential(2)}`);

  const summary = {
    engine: 'moonlab-wasm-3qubit',
    honest_label: 'Classical CPU state-vector simulator (NOT quantum hardware; outside Lean trust base)',
    qubits: 3,
    dim: 8,
    distinct_rays: 36,
    ueb_operators: 64,
    n_states: N_STATES,
    stream_seed: 2026,
    stream_first5: first5,
    max_ortho_err: maxOrthoErr,
    max_sym_err: maxSymErr,
    max_idemp_err: maxIdempErr,
    max_distinct_overlap2: maxDistinctOv,
    max_ueb_unitary_err: maxUebUnitErr,
    max_ueb_hs_err: maxUebHsErr,
    max_gate_invariance_dev: maxGateDev,
    max_born_completeness_dev: maxBornDev,
    max_teleport_fidelity_err: maxTeleportErr,
    all_passed: failures === 0,
  };
  fs.mkdirSync(path.join(ROOT, 'results'), { recursive: true });
  fs.writeFileSync(path.join(ROOT, 'results', 'moonlab_ueb_report.json'), JSON.stringify(summary, null, 2) + '\n');
  console.log('RESULT_JSON ' + JSON.stringify(summary));
  process.exit(failures === 0 ? 0 : 1);
})().catch((e) => { console.error(e); process.exit(2); });
