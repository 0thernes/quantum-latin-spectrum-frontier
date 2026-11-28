<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# System & Proof Architecture (`quantum-latin-spectrum-frontier`, v2.1.0)

## High-Level Verification Topology

```mermaid
flowchart TD
  D1["Exact Witnesses (data/exact_witnesses.json)"] --> L1["Zero-Mathlib Lean 4.35.0 (lean/: 31 Palomar Targets, 48 Decls)"]
  D2["Full-Spec Spectrum Ledger (87/87 v>=8, 14/19 v=7)"] --> S0["Zero-Float Symbolic Verifier (python/verify_spectrum_exact_symbolic.py: Q(i,sqrt2,sqrt3,sqrt5) + SymPy POA(6,28))"]
  L1 --> K6["6 Independent Kernels (lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron)"]
  D1 --> P1["Polyglot Native Verifiers (NASM x64, C11+Fuzz+CBMC, C++20, Rust, Zig, Eshkol, Python Oracle+Mutation)"]
  D1 --> S1["Vendored MIT Classical Quantum Stack (Moonlab 3q WASM, QGTL diffgeo, QRNG C11)"]
  D3["Numerical Frontier (data/numerical_frontier.json) — Strictly Isolated"] --> P2["AMS-LaTeX Paper (v2.1.0) + Interactive SVG Proof Dependency DAG Site (docs/site/)"]
  K6 --> P2
  S0 --> P2
  P1 --> P2
  S1 --> P2
```

## Module Dependency Hierarchy (`lean/`)

1. **`QlsFrontier/Rings.lean`** — Zero-Mathlib exact ring & field arithmetic (`ZSqrt d`, `ZBiQuad`, `ZBiQuad2_113`, `ZCubic13`, `Zeta6`, `ExactScalarRing`, `intCast`, `ringPow`, `PositiveDefiniteField`, `ExactField`).
2. **`QlsFrontier/Definitions.lean`** — Literal definitions (`IsQLS`, `IsISQLS`, `IsMCISQLS`, `IsMCQLS`, `IsPOA`, `IsComplexHadamard`, `schurQLS`, `FinAbelianGroup`).
3. **`QlsFrontier/SortedCert.lean`** — Linear-time $O(N)$ strictly-sorted lexicographic distinctness theorem (`strictlySorted_pairwise_ne`) and canonical orientation bridge (`canonSignInt_ne_imp_ne_and_ne_neg`, `zsqrtCanonFlat`, `zbiquad2_113CanonFlat`, `zcubic13CanonFlat`).
4. **`QlsFrontier/TheoremsGeneral.lean`** — 12 general theorems: `ISQLS(4)` impossibility, complete complex rigidity of $\mathbb{Z}_5$-covariant `ISQLS(5)` (`thm_z5_covariant_isqls5_classical`), Björck modular invariant + literal $\alpha_p^k \ne 1$ + Paley Hadamard cancellation, universal Musto–Vicary Hadamard Schur-product `IsQLS`, Dual-Punctured Odd-Order Decomposition + subspace ray disjointness, Group-Translation Covariant reduction, Unrestricted Quantum Direct Product (both `IsISQLS` and literal `IsMCISQLS` over `ExactField`), $\mathbb{CP}^{n-1}$ equal-norm real-ray bridge, and infinite rational curves `MCISQLS(7)(t)` & `MCISQLS(11)(t)`.
5. **`QlsFrontier/Witnesses{Bjorck,Order5,MCISQLS}.lean`** — Machine-checked certificates for Paley autocorrelation ($p \in \{7,11,19,23,31\}$), Björck $C_p$, Petrescu $BH(7,6)$, Golden $\POA(5,20)$, Sparse $\QLS(5,25)$, and ALL NINE $\MCISQLS(7,8,9,11,13,16,17,19,23)$ orders (11 witnesses).
6. **`QlsFrontier/{NonVacuity,AdversarialTests}.lean`** — 9 explicit non-vacuity witnesses (including quotient rational division field `RatQ : ExactField` and classical $\mathbb{Z}_5$ `ISQLS(5)`) and 8 formal boundary/tamper refutations (including tampered `MCISQLS(13)` & `MCISQLS(16)`).
7. **`Challenge.lean` / `Solution.lean` / `PalomarChallenge.lean` / `PalomarSolution.lean` / `VerifyAxioms.lean`** — Palomar Comparator boundary (`31` targets, `48` audited `#print axioms` declarations, `formalization.yaml`).
