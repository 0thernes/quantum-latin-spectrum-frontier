<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Claims Ledger and Statement-Fidelity Audit

Every mathematical and computational claim in this repository is strictly classified into one of five epistemic tiers: `[LEAN-6K]`, `[EXACT-COMP]`, `[PAPER]`, `[NUMERICAL]`, or `[OPEN]`.

## Headline Claims Matrix

| ID | Claim | Epistemic Tier | Primary Evidence | Independent Cross-Check |
| :--- | :--- | :--- | :--- | :--- |
| **C1** | No `ISQLS(4)` exists over any positive-definite field ($\mathbb{C}$, $\mathbb{R}$, subfields) | `[LEAN-6K]` | `Palomar.thm_isqls4_impossible` | `NonVacuity.lean` (`ISQLS(3)` exists) |
| **C2** | Björck $\alpha_p$ ($p = 4m+3 \ge 7$) satisfies $c_k \equiv 1 \pmod{m+1}$, so $\alpha_p^k \ne 1$ for all $k \ge 1$ | `[LEAN-6K]` | `Palomar.thm_bjorck_non_cyclotomic` | Sharp at $m=0$ (`refute_bjorck_m0_cyclotomic`), C11 50k fuzz, Eshkol |
| **C3** | Deterministic Cyclic-Venn Björck $C_{23}$ yields exact `QLS(23, 528)`, closing all $v \ge 12$ (`1/1`) | `[LEAN-6K]` | `Palomar.thm_bjorck_p23_card_528` | SymPy, Rust, Zig, C11, C++20, Python `Fraction` |
| **C4** | Deterministic Cyclic-Venn yields $p^2-1$ for $p \in \{11, 19, 31, 43, 47\}$ | `[LEAN-6K]` ($p\le 31$) / `[EXACT-COMP]` ($43,47$) | `Palomar.thm_bjorck_p11_p19_p31_cyclic_venn` | Rust, Zig, C11, C++20, SymPy |
| **C5** | Dual-Punctured Odd-Order Decomposition builds exact `QLS(2m-1)` on $\mathbb{C}^{m-1} \oplus \mathbb{C}^m$ | `[LEAN-6K]` | `Palomar.thm_dual_punctured_odd_order` | Paper Section 4 |
| **C6** | Exact Golden-Ratio `POA(5, 20)` over $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$ and Sparse `QLS(5, 25)` over $\frac{1}{2\sqrt{6}}\mathbb{Z}[\sqrt{6},\sqrt{10}]$ | `[LEAN-6K]` | `Palomar.thm_golden_poa5_card_20`, `Palomar.thm_sparse_qls5_card_25` | SymPy, ISO C11, Python `Fraction` |
| **C7** | Complete exact closure of `QLS(9)` (`13/13`) and `QLS(11)` (`73/73`) — together with `QLS(23, 528)` (`1/1`), closing **87/87 = 100% of all open cases for $v \ge 8$** | `[EXACT-COMP]` | `data/spectrum_closure_ledger.json` + SymPy-verified Das–Kumar `POA(6,28)` | Theorem C5 + Lean order-5 blocks + `tests/test_all.py` |
| **C8** | Exact closure of `14/19` open `QLS(7)` cases, including `QLS(7, 41)` (Björck $C_7$) & `QLS(7, 45)` (Petrescu $BH(7,6)$) | `[LEAN-6K]` ($41,45$) / `[EXACT-COMP]` ($12$ others) | `Palomar.thm_bjorck_p7_card_41`, `Palomar.thm_petrescu_p7_card_45`, `spectrum_closure_ledger.json` | ISO C11, Rust, Zig, SymPy |
| **C9** | Group-Translation Covariant `ISQLS(n)` reduction on any finite abelian group $G$ | `[LEAN-6K]` | `Palomar.thm_group_covariant_mcisqls` | Paper Section 5 |
| **C10** | Unrestricted Quantum Direct Product `ISQLS(n) × (ISQLS(m), QLS(m)) → ISQLS(nm)` for ALL $n, m \ge 1$ | `[LEAN-6K]` | `Palomar.thm_mcisqls_direct_product` | Removes odd-$n$ restriction of `arXiv:2609.24653` Lemma 4.5 |
| **C11** | Infinite 1-parameter rational families `MCISQLS(7)(t)` and `MCISQLS(11)(t)` for all $(p, q) \in \mathbb{Z}^2$ | `[LEAN-6K]` | `Palomar.thm_mcisqls7_rational_family`, `Palomar.thm_mcisqls11_rational_family` | C11 50k fuzz, Rust, Eshkol 1681-pt + tangent check |
| **C12** | Seven exact symbolic `MCISQLS(n)` witnesses across $n \equiv 0, 1, 3 \pmod 4$: $n \in \{7, 8, 9, 11, 16, 17, 19\}$ | `[LEAN-6K]` ($7,8,9,11,17,19$) / `[EXACT-COMP]` ($16$) | `Palomar.thm_mcisqls_7_half_int`, `Palomar.thm_mcisqls_7_quarter_int`, `Palomar.thm_mcisqls_8_zsqrt2`, `Palomar.thm_mcisqls_9_f32_golden`, `Palomar.thm_mcisqls_11_third_int`, `Palomar.thm_mcisqls_11_fifth_int`, `Palomar.thm_mcisqls_17_int`, `Palomar.thm_mcisqls_19_int` + SymPy `n16_q_sqrt2_sqrt113` | x86-64 NASM 128-bit, ISO C11, C++20, Rust, Zig, Eshkol, Python `Fraction` |
| **C13** | 3-qubit Musto–Vicary 64-operator UEB from `MCISQLS(8)` & Fubini–Study metric $g_{tt}(t)$ on `MCISQLS(7)(t)` | `[NUMERICAL]` (classical sim.) | `results/moonlab_ueb_report.json`, `results/qgtl_metric_report.json` | Bit-exact C11/JS QRNG mixer parity; outside Lean trust base |
| **C14** | Numerical $10^{-15}$ witnesses for `QLS(7)` `{37, 38, 39, 40, 42}` | `[NUMERICAL]` | `data/numerical_frontier.json` | Residual $\le 1.84 \times 10^{-15}$, $\sin\theta \ge 0.059$; exact proof **OPEN** |
| **C15** | Non-classical 2-unitary `OQLS` pairs at $d = 8, 9$; `MCOQLS(d < 64)` | `[NUMERICAL]` / `[OPEN]` | `data/numerical_frontier.json` | `(25/81, 18/81)` at $5.55 \times 10^{-16}$; `MCOQLS(d < 64)` **OPEN** |

## What Would Prove Us Wrong

Any single item below would falsify a corresponding headline claim:

1. **Formal Kernel Failure (falsifies C1–C6, C8–C12):** Any of the six independent Lean 4.35.0 kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) rejecting a target in `lean/comparator.json`, or `lean/VerifyAxioms.lean` reporting `sorryAx`, `Lean.ofReduceBool`, or any custom axiom outside `[propext, Classical.choice, Quot.sound]`.
2. **Statement-Fidelity Drift (falsifies C1–C12):** Exhibiting a mismatch between any mathematical definition in `lean/QlsFrontier/Definitions.lean` (`IsQLS`, `IsISQLS`, `ExactScalarRing`, `PositiveDefiniteField`) and the standard complex quantum Latin square definition in Musto & Vicary (2016) / Zhang, Lv & Cao (2026) — e.g., an empty or vacuous domain (ruled out by `NonVacuity.lean`).
3. **Exact Arithmetic Counterexample (falsifies C7, C12 for $n=16$):** Any nonzero inner product or ray collision in `data/exact_witnesses.json` or `data/spectrum_closure_ledger.json` when re-evaluated in exact rational/algebraic arithmetic via `reference/oracle.py` or an independent computer algebra system.
4. **Classical Stack Residual Regression (falsifies C13):** Any Moonlab 3-qubit UEB residual exceeding $10^{-12}$, any QGTL $g_{tt}(t)$ discrepancy exceeding $10^{-7}$, or any divergence between `stack/qls_qrng.c` and the JS BigInt mixer stream.
