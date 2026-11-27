<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing

Contributions that strengthen formal proofs, close open mathematical cases (such as exact algebraic witnesses for `QLS(7)` `{37, 38, 39, 40, 42}`, sporadic `MCISQLS(5, 12, 13, 15, 20, 32)`, or `MCOQLS(d < 64)`), or improve differential verification are welcome.

## Workflow Policy (Build Standard v1.2.0 R1–R4)
- **Direct-to-`main` cadence:** Maintainer commits and pushes go straight to `main` with no git hooks, no commit/tag signing gates, no branch-protection walls, and no PR templates.
- **Report-only audits:** CI workflows run automatically on every push to `main` and report exact kernel/verifier status transparently.

## Technical Standards
1. **Lean 4.35.0:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; all `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; `lake build` and `lake env leanchecker --fresh PalomarSolution` must pass with zero warnings.
2. **Polyglot Verifiers:** Rust must retain `#![forbid(unsafe_code)]` and pass `cargo clippy --all-targets -- -D warnings`; C11/C++20 must compile cleanly under `-Wall -Wextra -Werror -Wconversion -Wshadow`.
3. **Epistemic Honesty:** Never mix `[NUMERICAL]` witnesses into `data/exact_witnesses.json` or Lean claims.
4. **Licensing:** Code is Apache-2.0; paper, documentation, figures, and data are CC-BY-4.0 (see `REUSE.toml`).
