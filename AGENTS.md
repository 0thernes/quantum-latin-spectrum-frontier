<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Agent Instructions (`AGENTS.md`)

- **Project:** `quantum-latin-spectrum-frontier` (`0TH-2026-022`, Alexander Stephen Donahue, Independent Researcher, Spokane, WA, USA — always use `Independent Researcher, Spokane, WA, USA` as affiliation, never any corporate or LLC suffix).
- **Lean 4.35.0 Trust Base (`lean/`):** Zero Mathlib, `module` system (`@[expose] public section`), zero `sorry`/`admit`/`native_decide`/custom axioms in production files (`PalomarChallenge.lean` is intentionally excluded from `defaultTargets`). Always run `lake build && lake build PalomarChallenge && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution` after edits, and keep `results/lean_axioms.txt` and `README.md` synchronized (`python scripts/check_readme_axioms.py`).
- **Epistemic Discipline:** Keep exact proofs (`data/exact_witnesses.json`, `data/spectrum_closure_ledger.json`) strictly separate from floating-point evidence (`data/numerical_frontier.json`) and classical simulations (`stack/`, `eshkol/`).
- **Build Standard Rules (R1–R8):** Never add git hooks, branch protection, commit signing, Dependabot/Renovate, PR templates, or Copilot/CodeRabbit files. Commit and push straight to `main`.
