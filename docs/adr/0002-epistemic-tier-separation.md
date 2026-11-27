<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0002: Strict Five-Tier Epistemic Separation & Honest Quantum-Stack Labelling

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
This project spans formally kernel-checked theorems, exact symbolic algebra, double-precision numerical searches (`QLS(7)` tail `{37,38,39,40,42}` and 2-unitary `OQLS` pairs), and classical CPU quantum-information simulations (vendored MIT Moonlab, QGTL, and QRNG integer mixers).

## Decision
1. Tag every claim explicitly with one of five mutually exclusive tiers: `[LEAN-6K]`, `[EXACT-COMP]`, `[PAPER]`, `[NUMERICAL]`, or `[OPEN]`.
2. Isolate all double-precision outputs strictly inside `data/numerical_frontier.json`, never inside `data/exact_witnesses.json` or Lean modules, and require explicit Hermitian projective ray separation ($\min\sin\theta$) on every numerical witness.
3. Explicitly label Moonlab, QGTL, QRNG, and Eshkol stages as classical CPU computations outside the Lean 4.35.0 proof trust base.

## Consequences
- Eliminated an early floating-point ray-overcounting bug on 2-unitary `OQLS` pairs (recorded transparently in `ERRATA.md`).
- Auditors can immediately verify which claims are kernel-proved theorems versus numerical evidence or open problems.
