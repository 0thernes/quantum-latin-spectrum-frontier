<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Hardening Audit Index & Table of Contents (`3 × 1,000` Indexed Checks)

This document defines the canonical **1,000-check hardening index (`H0001`–`H1000`)** executed automatically across **three full iterative hardening cycles** (`docs/reviews/cycle{1,2,3}_report.json` and `HARDENING_LOG.md`) by `scripts/harden_3x1000.py`.

Every finding discovered in any cycle is classified strictly into one of the **10 Build Standard v1.2.0 taxonomy classes (Rule R7)**:
`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.

---

## Table of Contents

| Section | Check Range | Count | Domain |
|---|---:|---:|---|
| 1 | `H0001`–`H0150` | 150 | Pure Zero-Mathlib Lean 4.35.0 Formalization & 6-Kernel Palomar Hygiene |
| 2 | `H0151`–`H0350` | 200 | Polyglot Native & Exact Engines (NASM, C11, C++20, Rust, Zig, Eshkol, Python) |
| 3 | `H0351`–`H0500` | 150 | Vendored MIT Tsotchke Quantum Stack (Moonlab, QGTL, QRNG) & Honest Labelling |
| 4 | `H0501`–`H0650` | 150 | Exact Symbolic Data Ledgers, Numerical Frontier & Cross-Document Parity |
| 5 | `H0651`–`H0800` | 150 | AMS-LaTeX Manuscript, Citations, Vector Figures & Clean-Room arXiv Tarball |
| 6 | `H0801`–`H0900` | 100 | Interactive Proof Blueprint (`docs/site/`) WCAG 2.2 AA & Strict CSP |
| 7 | `H0901`–`H1000` | 100 | Build Standard v1.2.0 (R1–R8), Playbook v1.3, SPDX/REUSE & Security Hygiene |
| **Total** | **`H0001`–`H1000`** | **1,000** | **Executed across 3 full cycles = 3,000 indexed checks** |

---

## Detailed Section Breakdown

### Section 1 (`H0001`–`H0150`): Lean 4.35.0 Formalization & 6-Kernel Palomar Hygiene
- `H0001`–`H0020`: Toolchain pin (`leanprover/lean4:v4.35.0`), `lakefile.toml` zero-Mathlib check, unquoted linter options, `PalomarChallenge` excluded from `defaultTargets`, `comparator.json` schema & 22-target alignment.
- `H0021`–`H0050`: Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern` across all 15 `.lean` source files.
- `H0051`–`H0090`: Exact verification of all 32 audited declarations in `results/lean_axioms.txt` strictly within `[propext, Classical.choice, Quot.sound]` and verbatim synchronization with `README.md` (`scripts/check_readme_axioms.py`).
- `H0091`–`H0120`: Statement-fidelity checks between `Challenge.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `Solution.lean`, and `CLAIMS.md` / `paper/main.tex`; PalomarChallenge compactness (< 60 lines).
- `H0121`–`H0150`: Non-vacuity witnesses (`NonVacuity.lean`), adversarial boundary refutations (`AdversarialTests.lean`), `module` header & `@[expose] public section` coverage, SPDX headers, UTF-8/LF hygiene.

### Section 2 (`H0151`–`H0350`): Polyglot Native & Exact Engines
- `H0151`–`H0185`: x86-64 NASM (`asm/exact_gram_x64.asm`, `asm/asm_harness.c`, `asm/Makefile`) dual Win64/SysV ABI guards, callee-saved register preservation, 128-bit carry self-test, live execution check.
- `H0186`–`H0225`: ISO C11 (`c/verify_qls_c11.c`, `c/fuzz_qls.c`, `c/Makefile`) `-std=c11 -Wall -Wextra -Werror -Wconversion -Wshadow`, 100k fuzz iterations, `72/72` mutant kills, zero undefined behavior patterns.
- `H0226`–`H0255`: C++20 (`cpp/verify_qls_cpp20.cpp`, `cpp/Makefile`) strict `-std=c++20 -Werror`, quadratic ring template arithmetic, live execution check.
- `H0256`–`H0290`: Safe Rust (`rust/Cargo.toml`, `rust/src/main.rs`) `#![forbid(unsafe_code)]`, zero external crates, `cargo clippy -D warnings`, `cargo test --release`, `cargo run --release`.
- `H0291`–`H0315`: Zero-dep Zig (`zig/verify_qls.zig`) allocator cleanup (`defer`), `zig test`, `zig run` exact parity.
- `H0316`–`H0350`: Eshkol (`eshkol/qls_frontier.esk`, `results/eshkol_report.txt`), Python exact oracle (`reference/oracle.py`), and differential suite (`tests/test_all.py`).

### Section 3 (`H0351`–`H0500`): Vendored MIT Tsotchke Quantum Stack & Honest Labelling
- `H0351`–`H0400`: Moonlab WASM 3-qubit simulator (`third_party/moonlab/`, `stack/qls_moonlab.cjs`, `results/moonlab_ueb_report.json`) MIT license retention, 10/10 check pass, UEB residual $\le 10^{-15}$, honest classical CPU label.
- `H0401`–`H0450`: QGTL Fubini-Study differential geometry (`third_party/qgtl/`, `stack/qls_qgtl.c`, `results/qgtl_metric_report.json`) unmodified C source linkage, $450$ orthogonal pairs, $d_{\mathrm{FS}} = \pi/4$, $g_{tt}$ error $\le 10^{-7}$.
- `H0451`–`H0500`: QRNG C11 deterministic mixer (`third_party/quantum_rng/`, `stack/qls_qrng.c`, `results/qrng_report.json`) bit-exact KAT parity, explicit classical non-hardware disclaimer, `THIRD_PARTY_NOTICES.md` completeness.

### Section 4 (`H0501`–`H0650`): Exact Symbolic Data Ledgers, Numerical Frontier & Cross-Document Parity
- `H0501`–`H0550`: `data/exact_witnesses.json` structural validation, zero error assertions, Björck $p \in \{7,11,19,23,31,43,47\}$, Petrescu $P_7(0)$, Golden $\POA(5,20)$, Sparse $\QLS(5,25)$, all 7 `MCISQLS` witnesses.
- `H0551`–`H0600`: `data/spectrum_closure_ledger.json` completeness: `v=23` (`1/1`), `v=9` (`13/13`), `v=11` (`73/73` covering Table 6), `v=7` (`14/19` exact + `5` honest numerical); zero scratch paths in `python/*.py`.
- `H0601`–`H0650`: `data/numerical_frontier.json` strict `[NUMERICAL]` tagging, explicit projective ray separations ($\min \sin\theta > 0.05$), cross-document numerical consistency across `README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `ERRATA.md`, `paper/main.tex`, `docs/site/app.js`.

### Section 5 (`H0651`–`H0800`): AMS-LaTeX Manuscript, Citations, Vector Figures & Clean-Room Tarball
- `H0651`–`H0700`: `paper/main.tex` & `paper/build/main.log` ZERO warnings, ZERO overfull/underfull `\hbox`, ZERO undefined references/citations, honest AI/CRediT/COI disclosure, zero corporate LLC affiliation suffix.
- `H0701`–`H0740`: `paper/references.bib` & `results/citation_audit.json` 13/13 live API verified, 0 retractions, 0 uncited/missing keys.
- `H0741`–`H0770`: Vector TikZ `.tex` & Okabe-Ito `.svg` figures (`fig1`–`fig4`), valid XML/SVG parse, palette compliance.
- `H0771`–`H0800`: `dist/Donahue_2026_Quantum_Latin_Spectrum_Frontier.pdf` non-empty PDF signature & `dist/arxiv_submission.tar.gz` clean-room tarball contents (`main.tex`, `main.bbl`, `figures/fig1..4.tex`).

### Section 6 (`H0801`–`H0900`): Interactive Proof Blueprint (`docs/site/`) WCAG 2.2 AA & Strict CSP
- `H0801`–`H0835`: Strict Content-Security-Policy (`default-src 'none'`), zero inline `<script>`, zero inline `<style>`, zero `style=""` attributes, zero external CDNs, `.nojekyll` present.
- `H0836`–`H0870`: WCAG 2.2 AA accessibility: `<html lang="en">`, skip-link, semantic landmarks (`header`, `nav`, `main`, `footer`), ARIA tablist + keyboard navigation, `aria-live="polite"`, `prefers-reduced-motion`, `:focus-visible`, non-empty `alt` text on all 4 SVG figures.
- `H0871`–`H0900`: JavaScript syntax & math accuracy (`MCISQLS(7)(t)` exact rational formula check, all 22 Palomar targets, 11-engine matrix, responsive CSS rules).

### Section 7 (`H0901`–`H1000`): Build Standard v1.2.0 (R1–R8), Playbook v1.3, SPDX/REUSE & Security Hygiene
- `H0901`–`H0935`: Mandatory governance & legal files (`LICENSE`, `LICENSE-DOCS`, `LICENSES/*`, `REUSE.toml`, `CITATION.cff`, `VERSION`, `CHANGELOG.md`, `SECURITY.md`, `SUPPORT.md`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `ROADMAP.md`, `UPGRADING.md`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `llms.txt`, `llms-full.txt`, `repo.yaml`, `repo-standard.schema.json`).
- `H0936`–`H0965`: Build Standard R1–R8 negative checks: zero banned files (no `dependabot.yml`, no `renovate.json`, no PR template, no `copilot-instructions.md`, no `FUNDING.yml`, no `.coderabbit.yaml`, no pre-commit hooks), no corporate/LLC affiliation suffix anywhere, no unfilled template markers, no secrets/API keys, no hardcoded local machine paths in tracked repo files, `VERSION` matches `CITATION.cff` and `CHANGELOG.md` and `pyproject.toml`, `AGENTS.md` < 32 KiB, `CLAUDE.md` imports `@AGENTS.md`, `GEMINI.md` points to `AGENTS.md`.
- `H0966`–`H1000`: SPDX license headers on authored source/config files, `.github/workflows/{ci,pages}.yml` validity, `scripts/Audit-Repo.ps1` execution & Build Standard score verification, LF line endings on `.sh`/manifests, file size < 5 MiB.
