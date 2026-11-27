<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# System & Proof Architecture (`quantum-latin-spectrum-frontier`)

## High-Level Verification Topology

```mermaid
flowchart TD
  D1["Exact Witnesses (data/exact_witnesses.json)"] --> L1["Zero-Mathlib Lean 4.35.0 (lean/)"]
  D2["Spectrum Closure Ledger (87/87 v>=8)"] --> T1["Python Differential Suite (tests/test_all.py)"]
  L1 --> K6["6 Independent Kernels (lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron)"]
  D1 --> P1["Polyglot Native Verifiers (NASM x64, ISO C11, C++20, Rust, Zig, Eshkol, Python Fraction)"]
  D1 --> S1["Vendored MIT Classical Quantum Stack (Moonlab 3q WASM, QGTL diffgeo, QRNG C11)"]
  D3["Numerical Frontier (data/numerical_frontier.json) — Strictly Isolated"] --> P2["AMS-LaTeX Paper + Interactive Site"]
  K6 --> P2
  P1 --> P2
  S1 --> P2
```

## Module Dependency Hierarchy (`lean/`)

1. **`QlsFrontier/Rings.lean`** — Zero-Mathlib exact ring arithmetic (`ZSqrt d`, `ZBiQuad`, `Zeta6`, `ExactScalarRing`, `PositiveDefiniteField`).
2. **`QlsFrontier/Definitions.lean`** — Formal definitions (`IsQLS`, `IsISQLS`, `IsPOA`, `FinAbelianGroup`, Björck modular recurrence `bjorckC`).
3. **`QlsFrontier/SortedCert.lean`** — Linear-time $O(N)$ strictly-sorted lexicographic distinctness theorem (`strictlySorted_pairwise_ne`) enabling millisecond replay across all 6 kernels.
4. **`QlsFrontier/TheoremsGeneral.lean`** — General theorems (`ISQLS(4)` impossibility, Björck non-cyclotomic modular invariant, Dual-Punctured Odd-Order Decomposition, Group-Translation Covariant reduction, Unrestricted Quantum Direct Product, and infinite rational curves `MCISQLS(7)(t)` and `MCISQLS(11)(t)`).
5. **`QlsFrontier/Witnesses{Bjorck,Order5,MCISQLS}.lean`** — Machine-checked certificates for $C_p$ ($p \in \{7,11,19,23,31\}$), Petrescu $BH(7,6)$, Golden $\POA(5,20)$, Sparse $\QLS(5,25)$, and $\MCISQLS(7,8,9,11,17,19)$.
6. **`QlsFrontier/{NonVacuity,AdversarialTests}.lean`** — 4 explicit non-vacuity witnesses and 6 formal boundary/tamper refutations.
7. **`Challenge.lean` / `Solution.lean` / `PalomarChallenge.lean` / `PalomarSolution.lean` / `VerifyAxioms.lean`** — Palomar Comparator boundary (`22` targets, `32` audited `#print axioms` declarations).
