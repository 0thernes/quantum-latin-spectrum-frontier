<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0001: Zero-Mathlib Lean 4.35.0 Six-Kernel Architecture

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
Formal proofs of combinatorial and algebraic theorems can be verified against multiple independent proof checkers only if the trusted computing base (TCB) is minimal, deterministic, and avoids massive transitive dependency graphs or kernel-bypassing tactics (`native_decide`).

## Decision
1. Formalize all 22 headline theorems, 4 non-vacuity witnesses, and 6 adversarial boundary refutations in pure **zero-Mathlib Lean 4.35.0** using Lean 4's `module` system (`@[expose] public section`).
2. Ban `sorry`, `admit`, custom `axiom`, `unsafe`, and `native_decide` across all production modules; audit every declaration strictly within `[propext, Classical.choice, Quot.sound]`.
3. Eliminate quadratic $O(N^2)$ kernel blowup on large projective ray sets ($528$ rays on $C_{23}$, $190$ rays on $\MCISQLS(19)$) via a formally proved $O(N)$ strictly-sorted lexicographic distinctness lemma (`SortedCert.lean`).
4. Package a clean Palomar Comparator boundary (`PalomarChallenge.lean` excluded from `defaultTargets`, `PalomarSolution.lean`, `comparator.json`) replayed across all 6 kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) plus a CI negative tamper gate.

## Consequences
- Every kernel replays the complete proof suite in seconds on standard CPU runners.
- Zero external Lean packages or Mathlib version drift can ever break reproducibility.
