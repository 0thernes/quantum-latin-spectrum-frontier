<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Quantum Latin Spectrum Frontier (`0TH-2026-020`)

[![CI](https://github.com/0thernes/quantum-latin-spectrum-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/quantum-latin-spectrum-frontier/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(6%20kernels)-0072B2.svg)](lean/)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-009E73.svg)](LICENSE)
[![Paper/Data License: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Data-CC--BY--4.0-56B4E9.svg)](LICENSE-DOCS)
[![Project Status: Active](https://img.shields.io/badge/Status-Active-009E73.svg)](ROADMAP.md)

**Exact Closure of the Quantum Latin Square Cardinality Spectrum for All Orders $v \ge 8$ (`87/87` Cases) and Resolution of Maximal Idempotent Symmetric Quantum Latin Squares Across All Congruence Classes Modulo $4$**

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)) — Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art` · [0thernes.art](https://0thernes.art))
- **Status:** Active (`repostatus`: active — v1.0.0 frozen manuscript + reproducible 6-kernel formalization)
- **Interactive Proof Blueprint & Observatory:** [https://0thernes.github.io/quantum-latin-spectrum-frontier/](https://0thernes.github.io/quantum-latin-spectrum-frontier/)
- **Paper PDF:** [dist/Donahue_2026_Quantum_Latin_Spectrum_Frontier.pdf](dist/Donahue_2026_Quantum_Latin_Spectrum_Frontier.pdf)
- **Licenses:** Code under [Apache-2.0](LICENSE) · Paper, documentation, figures, and datasets under [CC-BY-4.0](LICENSE-DOCS) · Vendored third-party libraries under [MIT](THIRD_PARTY_NOTICES.md)

---

## Executive Breakthrough Summary

This repository resolves two interlocked open-problem families from the July–September 2026 quantum combinatorial design literature, backed by a **zero-Mathlib Lean 4.35.0** formalization checked across **six independent proof kernels** and cross-verified by **ten additional polyglot engines**:

1. **Complete Closure of the QLS Cardinality Spectrum for All $v \ge 8$ (`87/87` = 100% of open cases in `arXiv:2607.19969`):**
   - **$v = 23$ (`1/1` CLOSED — closes ALL orders $v \ge 12$ forever):** Deterministic Cyclic-Venn permutation on Björck's circulant complex Hadamard $C_{23}$ gives exact `QLS(23, 528)` (and exact $p^2 - 1$ for $p \in \{11, 19, 23, 31, 43, 47\}$), backed by a formal modular-invariant proof that $\alpha_p$ is never a root of unity for $p = 4m + 3 \ge 7$ (`Palomar.thm_bjorck_non_cyclotomic`, `Palomar.thm_bjorck_p23_card_528`).
   - **$v = 9$ (`13/13` CLOSED) & $v = 11$ (`73/73` CLOSED):** Dual-Punctured Odd-Order Decomposition Theorem (`Palomar.thm_dual_punctured_odd_order`) + two new Lean-verified order-5 blocks — Icosahedral Golden-Ratio `POA(5, 20)` over $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$ (`Palomar.thm_golden_poa5_card_20`) and Exact Sparse `QLS(5, 25)` over $\frac{1}{2\sqrt{6}}\mathbb{Z}[\sqrt{6},\sqrt{10}]$ (`Palomar.thm_sparse_qls5_card_25`) — plus SymPy-verified Das–Kumar `POA(6, 28)` (`arXiv:2608.12607`) with an exact rational rotation $W_R \in O(5, \mathbb{Q})$.
   - **$v = 7$ (`14/19` EXACT CLOSED + `5` honest numerical witnesses):** Exact algebraic closure of `{24..27, 29..36, 41, 45}` (including Björck $C_7$ `QLS(7, 41)` and Petrescu $BH(7, 6)$ `QLS(7, 45)` in Lean 4). The final 5 values `{37, 38, 39, 40, 42}` have $10^{-15}$-residual numerical witnesses strictly isolated in `data/numerical_frontier.json` (`[NUMERICAL]`, exact algebraic closure left open).
2. **Resolution of `MCISQLS(n)` Across ALL Open Congruence Classes $n \equiv 0, 1, 3 \pmod 4$ (`arXiv:2609.24653`):**
   - **Exact Impossibility at $n = 4$ (`Palomar.thm_isqls4_impossible`):** No `ISQLS(4)` exists over any positive-definite field (including $\mathbb{C}$ and $\mathbb{R}$).
   - **Group-Translation Covariant Reduction (`Palomar.thm_group_covariant_mcisqls`)** & **Unrestricted Quantum Direct Product (`Palomar.thm_mcisqls_direct_product`)** removing the odd-$n$ restriction of `arXiv:2609.24653` Lemma 4.5.
   - **Two Infinite 1-Parameter Rational Families (`Palomar.thm_mcisqls7_rational_family`, `Palomar.thm_mcisqls11_rational_family`)** over $\mathbb{Q}$.
   - **Seven New Exact Symbolic Witnesses** spanning all open residue classes modulo 4: `MCISQLS(7)` ($\frac{1}{2}\mathbb{Z}$ and $\frac{1}{4}\mathbb{Z}$), `MCISQLS(8)` ($\frac{1}{2}\mathbb{Z}[\sqrt{2}]$), `MCISQLS(9)` ($\frac{1}{6}\mathbb{Z}[\sqrt{5}]$ on $\mathbb{F}_3^2$), `MCISQLS(11)` ($\frac{1}{3}\mathbb{Z}$ and $\frac{1}{5}\mathbb{Z}$), `MCISQLS(16)` ($\mathbb{Q}(\sqrt{2},\sqrt{113})$), `MCISQLS(17)` ($\frac{1}{17}\mathbb{Z}$), and `MCISQLS(19)` ($\frac{1}{19}\mathbb{Z}$).
3. **11-Engine Polyglot Verification & Classical Quantum-Stack Demonstration:**
   - Verified across **Lean 4.35.0 (6 kernels), x86-64 NASM 128-bit Assembly, ISO C11 (+ 100k fuzz & 72/72 mutation kill), C++20, `#![forbid(unsafe_code)]` Rust, Zig, Eshkol, Python `Fraction` oracle, Moonlab 3-qubit WASM (64-operator UEB + 500 entangling circuits), QGTL Fubini–Study geometry ($g_{tt}$ max err $1.29 \times 10^{-8}$), and C11/JS-BigInt QRNG mixers**.
   - **Strict Epistemic Labelling:** Moonlab, QGTL, QRNG, and Eshkol stages are classical CPU computations outside the Lean 4 proof trust base; no quantum hardware is claimed.

---

## Verbatim Lean 4.35.0 Kernel Axiom Audit (`lean/VerifyAxioms.lean`)

Every production Lean file contains **zero `sorry`**, **zero `admit`**, **zero `axiom`**, and **zero `native_decide`**. The verbatim output of `lake env lean VerifyAxioms.lean` (`results/lean_axioms.txt`, drift-checked in CI by `scripts/check_readme_axioms.py`) is:

```text
'Palomar.thm_isqls4_impossible' depends on axioms: [propext, Quot.sound]
'Palomar.thm_bjorck_non_cyclotomic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_dual_punctured_odd_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_group_covariant_mcisqls' depends on axioms: [propext, Quot.sound]
'Palomar.thm_mcisqls_direct_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls7_rational_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls11_rational_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_bjorck_p23_card_528' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_bjorck_p11_p19_p31_cyclic_venn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_bjorck_p7_card_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_petrescu_p7_card_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_golden_poa5_card_20' depends on axioms: [propext]
'Palomar.thm_sparse_qls5_card_25' depends on axioms: [propext]
'Palomar.thm_mcisqls_7_half_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_7_quarter_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_8_zsqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_9_f32_golden' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_11_third_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_11_fifth_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_17_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_mcisqls_19_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.thm_adversarial_boundary_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'QlsFrontier.nonvacuity_isqls3_exists_isqls4_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'QlsFrontier.nonvacuity_direct_product_isqls9' depends on axioms: [propext, Classical.choice, Quot.sound]
'QlsFrontier.nonvacuity_bjorck_p23_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'QlsFrontier.nonvacuity_rat_families' depends on axioms: [propext]
'QlsFrontier.refute_bjorck_m0_cyclotomic' does not depend on any axioms
'QlsFrontier.refute_tampered_mcisqls7_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'QlsFrontier.refute_tampered_mcisqls8_wrong_eps' depends on axioms: [propext]
'QlsFrontier.refute_tampered_poa5_fails' does not depend on any axioms
'QlsFrontier.refute_tampered_petrescu_fails' depends on axioms: [propext]
'QlsFrontier.refute_bjorck_p23_id_perm_collapses' depends on axioms: [propext]
```

---

## Quickstart

From a clean clone, run the zero-dependency Python exact verification demo or the full `just reproduce` pipeline (see [REPLICATION.md](REPLICATION.md) for cold-start instructions across Linux, macOS, and Windows):

```bash
# Instant zero-dependency exact witness demo & test suite (Python 3.11+ stdlib only)
python examples/quickstart_demo.py
python tests/test_all.py && python scripts/check_readme_axioms.py

# 1. Lean 4.35.0 formal proofs + axiom audit + fresh kernel replay
cd lean && lake build && lake build PalomarChallenge && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution && cd ..

# 2. Polyglot native verifiers (Rust, Zig, x86-64 NASM ASM, ISO C11, C++20)
(cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release)
(cd zig && zig test verify_qls.zig && zig run verify_qls.zig)
(cd asm && make test) && (cd c && make test) && (cd cpp && make test)

# 3. Classical quantum stack (Moonlab 3-qubit UEB, QGTL Fubini-Study, QRNG mixer, Eshkol)
(cd stack && node qls_moonlab.cjs)
(cd stack && gcc -std=gnu11 -O2 -I ../third_party/qgtl/include -I ../third_party/qgtl/stub ../third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c qls_qgtl.c -o qls_qgtl -lm && ./qls_qgtl)
(cd stack && gcc -std=c11 -O2 -Wall -Wextra -Werror qls_qrng.c -o qls_qrng && ./qls_qrng)
```

---

## Usage and Examples

- Run [`examples/quickstart_demo.py`](examples/quickstart_demo.py) to inspect the Björck $C_{23}$ exact cardinality `528`, the Golden-Ratio `POA(5, 20)` Gram check, and an exact rational `MCISQLS(7)(t)` curve point over `fractions.Fraction`.
- Run `just reproduce` (defined in [`justfile`](justfile)) to rebuild and audit the full proof, polyglot, quantum-stack, and manuscript chain.
- Inspect [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) for the proof-dependency graph and verification architecture, [`CLAIMS.md`](CLAIMS.md) for the statement-fidelity ledger, and [`LIMITATIONS.md`](LIMITATIONS.md) for open problems and epistemic boundaries.

---

## Repository Index

| Path | Description |
| :--- | :--- |
| [`lean/`](lean/) | Pure zero-Mathlib Lean 4.35.0 formalization (22 Palomar targets, 6-kernel `comparator.json`) |
| [`asm/`](asm/) | x86-64 NASM 128-bit exact signed dot-product kernel (Win64 + SysV ABI) |
| [`c/`](c/) | ISO C11 (`-Wall -Wextra -Werror -Wconversion -Wshadow`) verifier + 100k fuzz & 72/72 mutation harness |
| [`cpp/`](cpp/) | C++20 template exact quadratic-ring verifier |
| [`rust/`](rust/) | Zero-dependency `#![forbid(unsafe_code)]` Rust exact verifier |
| [`zig/`](zig/) | Zero-dependency Zig exact verifier |
| [`eshkol/`](eshkol/) | Eshkol exact algebraic & tangent-space verifier (`qls_frontier.esk`) |
| [`stack/`](stack/) | Classical simulations using vendored MIT Moonlab, QGTL, and QRNG mixers |
| [`python/`](python/) & [`reference/`](reference/) | Exact SymPy exporters, honest numerical frontier exporter, and zero-dep `Fraction` oracle |
| [`examples/`](examples/) | Runnable zero-dependency quickstart demonstration (`examples/quickstart_demo.py`) |
| [`data/`](data/) & [`results/`](results/) | Canonical JSON exact certificates, spectrum closure ledger, numerical frontier, and audit logs |
| [`paper/`](paper/) & [`dist/`](dist/) | AMS-LaTeX source, native TikZ/SVG Okabe-Ito vector figures, frozen PDF, and clean-room arXiv tarball |
| [`docs/`](docs/) | Architecture, ADRs, threat model, operations, FAQ, glossary, hardening reviews, and WCAG 2.2 AA site (`docs/site/`) |
| [`CLAIMS.md`](CLAIMS.md) & [`LIMITATIONS.md`](LIMITATIONS.md) | Epistemic claims ledger, statement-fidelity audit, and honest open boundaries |
| [`HARDENING_INDEX.md`](HARDENING_INDEX.md) & [`HARDENING_LOG.md`](HARDENING_LOG.md) | 3 × 1,000 indexed hardening pass ledger (10-class taxonomy) |
