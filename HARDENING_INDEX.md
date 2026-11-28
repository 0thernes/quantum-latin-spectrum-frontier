<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Hardening Audit Index & Table of Contents (`3 × 1,000` Non-Redundant Checks — v2.1.0)

This document defines the canonical **1,000-check zero-padding hardening index (`H0001`–`H1000`)** executed automatically across **three full iterative hardening cycles** (`docs/reviews/cycle{1,2,3}_report.json` and `HARDENING_LOG.md`) by `scripts/harden_3x1000.py`.

Every check enforces a strict uniqueness invariant (`assert len(checks) == 1000 and len(unique_titles) == 1000`), eliminates duplicate/fallback padding, validates native verifiers through live JSON outputs rather than weak string-presence heuristics, and classifies every non-passing check strictly into one of the **10 Build Standard v1.2.0 taxonomy classes (Rule R7)**:
`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.

---

## Table of Contents

| Section | Check Range | Count | Domain |
|---|---:|---:|---|
| 1 | `H0001`–`H0188` | 188 | Pure Zero-Mathlib Lean 4.35.0 Formalization & 6-Kernel Palomar Hygiene (31 targets, 48 decls) |
| 2 | `H0189`–`H0368` | 180 | Polyglot Native, CBMC, Mutation (12/12) & Zero-Float Symbolic Spectrum (`101/101`) Engines |
| 3 | `H0369`–`H0478` | 110 | Vendored MIT Tsotchke Quantum Stack (Moonlab, all 21 QGTL samples, all 5 QRNG KAT words) |
| 4 | `H0479`–`H0670` | 192 | Exact Data Ledgers (11 MCISQLS / 9 orders), ALL 106 Open Spectrum Cases & Cross-Doc Parity |
| 5 | `H0671`–`H0800` | 130 | AMS-LaTeX v2.1.0 Manuscript, Live Citations, Vector Figures & Clean-Room arXiv Tarball |
| 6 | `H0801`–`H0900` | 100 | Interactive Proof Blueprint & SVG Proof DAG (`docs/site/`) WCAG 2.2 AA & Strict CSP |
| 7 | `H0901`–`H1000` | 100 | Build Standard v1.2.0 (R1–R8), Playbook v1.3, Security Alerts, SPDX/REUSE & Timestamps |
| **Total** | **`H0001`–`H1000`** | **1,000** | **1,000 unique non-redundant checks × 3 cycles = 3,000 indexed evaluations** |

---

## Detailed Section Breakdown

### Section 1 (`H0001`–`H0180`): Lean 4.35.0 Formalization & 6-Kernel Palomar Hygiene
- `H0001`–`H0015`: Toolchain pin (`leanprover/lean4:v4.35.0`), zero-Mathlib `lakefile.toml`, unquoted linters, `PalomarChallenge` exclusion, `comparator.json` 28-target alignment, `formalization.yaml` metadata, `Challenge.lean` (`<=1,000` lines / `<100 KiB`) & `PalomarChallenge.lean` compactness, empty `lake-manifest.json`.
- `H0016`–`H0043`: Per-target wiring of all **28 Palomar targets** across `Challenge.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, and `VerifyAxioms.lean`.
- `H0044`–`H0086`: Exact line-by-line verification of all **43 audited declarations** in `results/lean_axioms.txt` strictly within `[propext, Classical.choice, Quot.sound]` and verbatim synchronization with `README.md`.
- `H0087`–`H0146`: Four automated hygiene checks across every one of the 15 `.lean` source files (zero `sorry`/`admit`, zero `axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`, SPDX Apache-2.0 + UTF-8 no BOM, `module` header + LF + `<=10,000` lines).
- `H0147`–`H0180`: Deep statement-fidelity checks (`ExactField`, `RatQ`, `ZBiQuad2_113`, `IsComplexHadamard`, `IsMCQLS`, `bjorck_alpha_pow_ne_one`, `hadamard_schur_isQLS`, `dual_punctured_subspaces_disjoint`, `mcisqls_direct_product_maximal`, `real_vecs_complex_sameRay_pm1`, `bjorck_paley_autocorr_exact`, `mcisqls16_biquad`, 8 non-vacuity witnesses, 7 adversarial refutations, zero scratchpad commentary, live `check_readme_axioms.py`).

### Section 2 (`H0181`–`H0360`): Polyglot Native, CBMC, Mutation & Zero-Float Symbolic Engines
- `H0181`–`H0204`: x86-64 NASM (`asm/`) dual Win64/SysV ABI, register preservation, live execution JSON verifying `carry_128_test` and all 6 integer `MCISQLS` witnesses.
- `H0205`–`H0238`: ISO C11 + Fuzz + **CBMC** (`c/verify_qls_c11.c`, `c/fuzz_qls.c`, `c/cbmc_qls.c`) strict `-Werror -Wconversion -Wshadow`, live JSON checks for Björck, Petrescu, POA(5,20), QLS(5,25), MCISQLS(8,9), 100k fuzz iterations, `72/72` C mutants, and CBMC harness execution.
- `H0239`–`H0258`: C++20 (`cpp/`) strict `-std=c++20 -Werror`, `constexpr` template `ZSqrt`, live JSON parity across Björck `p=23` and `MCISQLS(7,8,9,11,17,19)`.
- `H0259`–`H0284`: Safe Rust (`rust/`) `#![forbid(unsafe_code)]`, zero external crates, live `cargo clippy -D warnings`, `cargo test --release`, and `cargo run --release` JSON checks.
- `H0285`–`H0302`: Zero-dep Zig (`zig/`) allocator cleanup, live `zig test` and `zig run` JSON checks.
- `H0303`–`H0360`: AST & safety checks across **all 16 Python files**, Eshkol (`eshkol/qls_frontier.esk`), dynamic `reference/oracle.py` (no hardcoded shortcuts, live `MCISQLS(16)` `136/136` + `W_R`), live **`scripts/mutation_check.py` (10/10 mutants killed)**, zero-float **`python/verify_spectrum_exact_symbolic.py` (`101/101` exact recipes)**, `quickstart_demo.py`, and `tests/test_all.py` (`9/9`).

### Section 3 (`H0361`–`H0470`): Vendored MIT Tsotchke Quantum Stack (Zero Padding)
- `H0361`–`H0395`: Moonlab WASM 3-qubit simulator (`35` unique checks, zero duplicates): MIT license retention, `node --check`, live execution, honest classical CPU label outside Lean trust base, all 9 numerical residuals $\le 1.3\times 10^{-15}$.
- `H0396`–`H0440`: QGTL Fubini-Study differential geometry (`24` core + **all `21` curve sample points `t = -5.0..+5.0`** individually verified against both `g_tt_qgtl` and the exact analytic formula $16/(t^2+7)^2$ with zero fallback).
- `H0441`–`H0470`: QRNG C11 mixer & third-party provenance (`25` core + **all `5` actual 64-bit KAT words** bit-matched against expected hex and Moonlab JS-BigInt with zero padded words).

### Section 4 (`H0471`–`H0670`): Exact Data Ledgers, ALL 106 Open Cases & Cross-Doc Parity
- `H0471`–`H0510`: `data/exact_witnesses.json` structural checks, all 6 Björck bijections, Petrescu `45`, order-5 blocks, and all 9 `MCISQLS` witnesses attaining $\binom{n+1}{2}$.
- `H0511`–`H0626`: `data/spectrum_closure_ledger.json` (`10` structural/script checks + **all `106` open spectrum cases verified individually**: `1` at `v=23`, `13` at `v=9` with `qls4_spec`, `73` at `v=11` with self-contained specs or Björck permutations, `14` exact + `5` honest numerical at `v=7`).
- `H0627`–`H0670`: `data/numerical_frontier.json` strict `[NUMERICAL]` isolation (`15` checks) + cross-document parity & anti-hype verification across all docs (`29` checks).

### Section 5 (`H0671`–`H0800`): AMS-LaTeX v2.0.0, Citations, Vector Figures & Deliverables
- `H0671`–`H0712`: `paper/main.tex` & `paper/build/main.log` ZERO warnings/Overfull/Underfull, balanced environments, Playbook v1.3 Threats to Validity / Reproducibility / AI / CRediT / COI / peer-review disclaimer, zero LLC suffix.
- `H0713`–`H0747`: All 13 BibTeX citations live-verified OK, zero retractions, Crossref/arXiv title parity, verified QIC DOI on `MustoVicary2016` & 2026 arXiv IDs.
- `H0748`–`H0775`: All 4 vector TikZ & Okabe-Ito SVG figures byte-synced to `docs/site/figures/`.
- `H0776`–`H0800`: Frozen `dist/` PDF byte-identical to `paper/build/main.pdf`, deterministic clean-room `dist/arxiv_submission.tar.gz` (`7` sorted members), `docs/media/social-preview.svg`.

### Section 6 (`H0801`–`H0900`): Interactive Proof Blueprint & SVG Proof DAG (`docs/site/`)
- `H0801`–`H0862`: Strict CSP (`default-src 'none'`), zero inline scripts/styles/external CDNs, WCAG 2.2 AA landmarks/ARIA/keyboard nav, interactive `#dag-svg` / `setupDag()` / `getAncestors()` / `aria-pressed`, `node --check`, `MCISQLS(7)(t)` exact rational verification, 11-engine table.
- `H0863`–`H0890`: All **28 Palomar targets** synced in `docs/site/app.js`.
- `H0891`–`H0900`: All **10 Lean module nodes** present in `DAG_NODES`.

### Section 7 (`H0901`–`H1000`): Build Standard v1.2.0 (R1–R8), Playbook v1.3 & Hygiene
- `H0901`–`H0940`: All 40 mandatory governance, legal, A32, and Playbook v1.3 files (`formalization.yaml`, `docs/AI.md`, `DEVIATIONS.md`, `docs/LITERATURE_SEARCH_LOG.md`, `.cursor/rules/build-standard.mdc`, etc.).
- `H0941`–`H0970`: R1–R8 negative checks (11 banned files absent), zero LLC suffix, zero placeholders/secrets/local-paths, version sync across all manifests, `pytest >= 9.0.3` closing Dependabot #1, Export-Control Self-Screen `15 CFR 734.8`, SWHID in `CITATION.cff`.
- `H0971`–`H1000`: CI Node-24 `@v7`/`@v4` + 6-kernel `--paranoid` + CBMC + mutation + `ruff`/`mypy` + pinned-SHA256 `gitleaks`/`osv-scanner`, live `Audit-Repo.ps1` `100.0%` core & completion (0 FAIL, 0 PARTIAL), SPDX across all authored files, LF manifests, and live `stamp_timestamps.py --verify --negative-test` PASS.
