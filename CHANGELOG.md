# Changelog

All notable changes to this repository are documented in this file following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and [Semantic Versioning](https://semver.org/).

## [2.1.0] - 2026-11-27

### Added
- **Three New Machine-Checked Breakthroughs in Zero-Mathlib Lean 4.35.0 (`31` Palomar Targets, `48` Audited Declarations):**
  - `Palomar.thm_mcisqls_13_cubic` (**Retires Sporadic Exception $n = 13$!**): Exact multiplicative-covariant `MCISQLS(13)` (`91/91` strictly distinct rays, $n \equiv 1 \pmod 4$) living in the totally-real cyclic abelian cubic ring `ZCubic13` $= \mathbb{Z}[\theta]/(\theta^3 - 11\theta^2 + 31\theta - 13)$ (discriminant $3136 = 56^2$, scaled by $52$), reducing the unresolved sporadic `MCISQLS` exceptions from 6 to 5 ($\{5, 12, 15, 20, 32\}$).
  - `Palomar.thm_mcisqls_23_zsqrt2`: Exact multiplicative-covariant `MCISQLS(23)` (`276/276` strictly distinct rays, $n \equiv 3 \pmod 4$) over $\frac{1}{23}\mathbb{Z}[\sqrt{2}]$.
  - `Palomar.thm_z5_covariant_isqls5_classical`: Complete complex rigidity theorem over ANY `PositiveDefiniteField` (including $\mathbb{C}$), proving that EVERY $\mathbb{Z}_5$-covariant `ISQLS(5)` core collapses strictly to the unique classical idempotent symmetric Latin square `|(3(i+j)) mod 5⟩` (cardinality 5) — ruling out non-classical $\mathbb{Z}_5$-covariant `ISQLS(5)` and `MCISQLS(5)` over $\mathbb{C}$.
- **9th Non-Vacuity Witness & 8th Adversarial Boundary Refutation:** Added `nonvacuity_z5_classical_isqls5` (instantiating the classical $\mathbb{Z}_5$ core over `intPosDefField`) and `refute_tampered_mcisqls13_fails` (confirming single-entry tamper rejection on `ZCubic13`).
- **Exact `QCubic13` Oracle & Expanded Mutation Suite (`12/12` Killed):** Extended `python/export_exact_witnesses.py`, `reference/oracle.py`, `scripts/mutation_check.py`, `tests/test_all.py`, `scripts/check_readme_axioms.py`, `paper/main.tex`, `docs/site/`, and `scripts/harden_3x1000.py` to cover all 31 Palomar targets, 48 axiom declarations, and 9 kernel-verified `MCISQLS` orders.

## [2.0.0] - 2026-11-27

### Added
- **Six New Statement-Fidelity & Formalization Theorems in Zero-Mathlib Lean 4.35.0 (`28` Palomar Targets, `43` Audited Declarations):**
  - `Palomar.thm_hadamard_schur_isQLS`: Universal Musto–Vicary Hadamard Schur-product theorem ($\Phi(H_1, P_\pi\overline{H_2}) \implies \mathrm{IsQLS}$).
  - `Palomar.thm_bjorck_alpha_pow_ne_one`: Literal algebraic proof that $\alpha_p^k \ne 1$ in any `ExactScalarRing` plus Paley Hadamard cancellation and exact Paley autocorrelation checks for $p \in \{7, 11, 19, 23, 31\}$.
  - `Palomar.thm_dual_punctured_subspaces_disjoint`: Formal ray disjointness between $\mathbb{C}^{m-1} \oplus 0$ and $0 \oplus \mathbb{C}^m$ proving strict cardinality additivity.
  - `Palomar.thm_mcisqls_direct_product_maximal`: Literal maximal-cardinality preservation (`IsMCISQLS(n) × (IsMCISQLS(m), IsMCQLS(m)) → IsMCISQLS(nm)`) over any true division field `ExactField` (instantiated with quotient rational field `RatQ`).
  - `Palomar.thm_real_vecs_complex_sameRay_pm1`: Complex projective equivalence bridge ($\mathrm{SameRay} \iff u = \pm v$ for equal-norm real vectors in $\mathbb{CP}^{n-1}$).
  - `Palomar.thm_mcisqls_16_biquad`: Upgrades `MCISQLS(16)` ($136/136$ rays, $0 \bmod 4$) from `[EXACT-COMP]` to **`[LEAN-6K]`** via `ZBiQuad2_113` (all 7 `MCISQLS` orders are now kernel-verified!).
- **100% Zero-Float Exact Symbolic Spectrum Verification (`python/verify_spectrum_exact_symbolic.py`):** Verifies all `101/101` exact spectrum recipes (`87/87` for $v \ge 8$ + `14/19` at $v = 7$) with zero floating-point rounding over $\mathbb{Q}(i, \sqrt{2}, \sqrt{3}, \sqrt{5})$ plus exact SymPy Das–Kumar `POA(6, 28)`, persisting full self-contained specs in `data/spectrum_closure_ledger.json`.
- **CBMC Bounded Model Checking (`c/cbmc_qls.c`) & Surgical Python Mutation Testing (`scripts/mutation_check.py`):** Verifies overflow freedom and exact algebraic ring laws in C11 and kills `10/10` surgical mutants in `reference/oracle.py`.
- **Interactive SVG Proof Dependency DAG (`docs/site/`):** Clickable, keyboard-accessible module dependency graph inside the WCAG 2.2 AA / strict-CSP Proof Blueprint.
- **Playbook v1.3 & Build Standard v1.2.0 Compliance Artifacts:** `formalization.yaml` (Palomar Registry metadata), `docs/AI.md`, `DEVIATIONS.md`, `docs/LITERATURE_SEARCH_LOG.md`, `docs/reviews/TEN_PASS_REVIEW.md`, `.cursor/rules/build-standard.mdc`, and `@./AGENTS.md` pointer in `GEMINI.md`.

### Fixed & Hardened
- Upgraded `pytest` in `requirements.lock.txt` from `8.3.5` to `9.2.0`, closing live GitHub Dependabot medium-severity alert #1 (`0` open alerts).
- Upgraded `reference/oracle.py` to dynamically verify all 9 `MCISQLS` witnesses (including `n = 8, 9, 16`), `POA(5, 20)`, `QLS(5, 25)`, Petrescu `BH(7, 6)`, and the rational bridge $W_R$ with zero hardcoded constants.
- Upgraded `scripts/check_readme_axioms.py` to enforce verbatim line-by-line parity of all 43 declarations in `results/lean_axioms.txt` inside `README.md` and `docs/site/app.js`.
- Upgraded `.github/workflows/ci.yml` and `pages.yml` to Node-24-native action releases (`actions/checkout@v7`, `setup-python@v7`, `setup-node@v7`, `upload-artifact@v7`, `attest-build-provenance@v4`) and added pinned-SHA256 `gitleaks`, `osv-scanner`, `ruff`, `mypy`, and `cbmc`.
- Replaced padded v1.0.0 checks in `scripts/harden_3x1000.py` with 1,000 distinct, non-redundant, falsifiable checks across 3 full cycles.

## [1.0.0] - 2026-11-26

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):** 22 Palomar headline targets across `QlsFrontier/{Rings,Definitions,TheoremsGeneral,SortedCert,WitnessesBjorck,WitnessesOrder5,WitnessesMCISQLS,NonVacuity,AdversarialTests}.lean`, audited across 32 declarations with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
- **Exact QLS Cardinality Spectrum Closure for All $v \ge 8$ (`data/spectrum_closure_ledger.json`):** 87/87 open cases closed (`v = 23`: 1/1, `v = 9`: 13/13, `v = 11`: 73/73), plus 14/19 exact closures at `v = 7` and 5 strictly separated `[NUMERICAL]` witnesses in `data/numerical_frontier.json`.
- **Exact `MCISQLS(n)` Resolution Across All Open Congruence Classes Mod 4 (`data/exact_witnesses.json`):** `ISQLS(4)` impossibility proof, Group-Translation Covariant Reduction, Unrestricted Quantum Direct Product theorem, infinite 1-parameter rational families `MCISQLS(7)(t)` and `MCISQLS(11)(t)`, and 7 closed-form witnesses (`n = 7, 8, 9, 11, 16, 17, 19`).
- **11-Engine Polyglot & Classical Quantum Stack:** x86-64 NASM 128-bit assembly (`asm/`), ISO C11 + 100k fuzz & 72/72 mutation kill (`c/`), C++20 (`cpp/`), `#![forbid(unsafe_code)]` Rust (`rust/`), Zig (`zig/`), Eshkol (`eshkol/`), Python stdlib `Fraction` oracle (`reference/`), Moonlab 3-qubit 64-operator UEB simulation (`stack/qls_moonlab.cjs`), QGTL Fubini–Study quantum metric (`stack/qls_qgtl.c`), and QRNG C11/JS-BigInt mixer twin (`stack/qls_qrng.c`).
- **Publication-Grade AMS-LaTeX White Paper (`paper/` -> `dist/`):** Native TikZ & Okabe-Ito SVG figures, 13 live-verified citations (`0` retractions), frozen PDF, and clean-room arXiv tarball.
- **Interactive WCAG 2.2 AA Proof Blueprint & Quantum-Latin Observatory (`docs/site/`).**
- **3 × 1,000 Indexed Hardening Cycles (`HARDENING_INDEX.md`, `HARDENING_LOG.md`, `docs/reviews/`).**
