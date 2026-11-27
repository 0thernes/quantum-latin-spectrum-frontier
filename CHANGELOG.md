# Changelog

All notable changes to this repository are documented in this file following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and [Semantic Versioning](https://semver.org/).

## [1.0.0] - 2026-11-26

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):** 22 Palomar headline targets across `QlsFrontier/{Rings,Definitions,TheoremsGeneral,SortedCert,WitnessesBjorck,WitnessesOrder5,WitnessesMCISQLS,NonVacuity,AdversarialTests}.lean`, audited across 32 declarations with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
- **Exact QLS Cardinality Spectrum Closure for All $v \ge 8$ (`data/spectrum_closure_ledger.json`):** 87/87 open cases closed (`v = 23`: 1/1, `v = 9`: 13/13, `v = 11`: 73/73), plus 14/19 exact closures at `v = 7` and 5 strictly separated `[NUMERICAL]` witnesses in `data/numerical_frontier.json`.
- **Exact `MCISQLS(n)` Resolution Across All Open Congruence Classes Mod 4 (`data/exact_witnesses.json`):** `ISQLS(4)` impossibility proof, Group-Translation Covariant Reduction, Unrestricted Quantum Direct Product theorem, infinite 1-parameter rational families `MCISQLS(7)(t)` and `MCISQLS(11)(t)`, and 7 closed-form witnesses (`n = 7, 8, 9, 11, 16, 17, 19`).
- **11-Engine Polyglot & Classical Quantum Stack:** x86-64 NASM 128-bit assembly (`asm/`), ISO C11 + 100k fuzz & 72/72 mutation kill (`c/`), C++20 (`cpp/`), `#![forbid(unsafe_code)]` Rust (`rust/`), Zig (`zig/`), Eshkol (`eshkol/`), Python stdlib `Fraction` oracle (`reference/`), Moonlab 3-qubit 64-operator UEB simulation (`stack/qls_moonlab.cjs`), QGTL Fubini–Study quantum metric (`stack/qls_qgtl.c`), and QRNG C11/JS-BigInt mixer twin (`stack/qls_qrng.c`).
- **Publication-Grade AMS-LaTeX White Paper (`paper/` -> `dist/`):** Native TikZ & Okabe-Ito SVG figures, 13 live-verified citations (`0` retractions), frozen PDF, and clean-room arXiv tarball.
- **Interactive WCAG 2.2 AA Proof Blueprint & Quantum-Latin Observatory (`docs/site/`).**
- **3 × 1,000 Indexed Hardening Cycles (`HARDENING_INDEX.md`, `HARDENING_LOG.md`, `docs/reviews/`).**
