<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Frequently Asked Questions (`FAQ`)

### 1. Is every single claim in this repository proved inside Lean 4?
No — and we separate the tiers explicitly in [`CLAIMS.md`](../CLAIMS.md). All 22 headline theorems (including `ISQLS(4)` impossibility, Björck non-cyclotomic invariance, `QLS(23, 528)`, the Dual-Punctured Odd-Order Decomposition, Golden `POA(5, 20)`, Sparse `QLS(5, 25)`, the unrestricted Direct Product, both infinite rational families, and `MCISQLS(7,8,9,11,17,19)`) are `[LEAN-6K]` kernel-proved. Exact closure of `QLS(9)` (`13/13`), `QLS(11)` (`73/73`), and `MCISQLS(16)` is `[EXACT-COMP]` in exact SymPy/polyglot arithmetic. Five `QLS(7)` values `{37,38,39,40,42}` and small-order 2-unitary `OQLS` pairs are strictly `[NUMERICAL]` (`[OPEN]` for exact algebraic proofs).

### 2. Why build a zero-Mathlib Lean 4.35.0 formalization?
Zero Mathlib removes hundreds of thousands of lines of external dependencies, eliminates upstream version breakage, keeps the trusted computing base tiny, and allows all six independent proof kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) to replay every theorem in seconds.

### 3. Does the Moonlab / QGTL / QRNG stack use real quantum hardware?
No. All three vendored MIT libraries execute strictly as **classical CPU simulations / deterministic integer arithmetic** outside the Lean 4.35.0 proof trust base.

### 4. Why were the five `QLS(7)` cases `{37, 38, 39, 40, 42}` not claimed as exact proofs?
Even though we constructed $10^{-15}$-residual real `DPOA(7,35)`, `DPOA(7,34)`, and `POA(7,41)` witnesses with positive ray separation, eliminating column 6 via the projection-sum identity still leaves 5 algebraic syzygies (Jacobian rank 39/44), preventing standard nonsingular Banach–Kantorovich certification. Per Playbook v1.3 epistemic honesty rules, they remain strictly `[NUMERICAL]` and explicitly open.
