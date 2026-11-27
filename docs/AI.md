<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AI-Contribution Statement and Venue Integrity Compliance (`docs/AI.md`)

Following the Defensible Independent AI-Assisted Research Playbook (v1.3) and current COPE, ICMJE, arXiv, Nature Portfolio, Zenodo, JOSS, and Mathlib disclosure norms:

## Formal AI-Contribution Statement

```text
AI-CONTRIBUTION STATEMENT
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648), independent researcher.
Human contributions (CRediT): Conceptualization; Methodology; Formal analysis
  (problem selection, definition & statement-fidelity audit); Validation; Writing – review & editing.
AI tools used: Google Antigravity / Gemini (2026-11-26 through 2026-11-27).
  - Google Antigravity / Gemini: assisted with algebraic ansatz search, Lean 4.35.0
    tactic synthesis across lean/QlsFrontier/*.lean, polyglot verifier engineering
    (ASM, C11, C++20, Rust, Zig, Eshkol, Python), SVG/TikZ figure generation, and
    manuscript drafting.
  - Every formal Lean theorem was checked from scratch by the Lean 4.35.0 kernel,
    leanchecker --fresh, leanchecker-paranoid, lean4lean, nanoda, con-leche, and
    con-ron via `lake check --paranoid` and `lake comparator --config comparator.json --paranoid`.
  - Every exact algebraic spectrum witness was verified in zero-float symbolic arithmetic
    (SymPy + independent Python stdlib Fraction oracle) and cross-checked across native engines.
  - Every bibliographic citation was live-resolved against Crossref and arXiv APIs
    with zero retractions (results/citation_audit.json).
Not done by AI: problem selection, epistemic boundary decisions, final statement sign-off,
  and release/publication decisions.
The author takes full responsibility for all content. No AI system is listed as an author.
```

## Venue-Specific Policy Alignment

| Venue | Applicable Requirement | Repository Compliance |
| :--- | :--- | :--- |
| **arXiv** | Human author assumes full responsibility; AI is not an author; endorsement required for first category submission | Single human author (`Alexander Stephen Donahue`), full disclosure in paper Section 6 and `docs/AI.md`; no fabricated arXiv ID |
| **COPE / ICMJE** | Disclose exact tools used and scope in Methods; humans accountable for accuracy and citations | Disclosed in `paper/main.tex`, `formalization.yaml`, and `docs/AI.md`; all 13 references live-audited (`results/citation_audit.json`) |
| **Nature Portfolio** | Assistive uses permitted with disclosure; no fabricated citations/data; no undisclosed LLM-generated core reasoning | All formal claims machine-verified by 6 independent Lean kernels and zero-float symbolic algebra; numerical frontier explicitly quarantined |
| **Zenodo** | AI as tool only; grounded in human-conducted research; disclose; no AI creator metadata | Single human creator in `CITATION.cff` and `formalization.yaml`; full tool disclosure |
| **Palomar Registry** | `formalization.yaml` required; `module` header on every `.lean` file; `Challenge.lean` <= 1,000 lines / 100 KiB; zero `sorry`/`native_decide`/custom axioms | `formalization.yaml` committed; `lake check --paranoid` + `lake comparator --paranoid` passing across all 6 kernels |
| **JOSS** | OSI license; tools/versions/scope disclosed; human author reviewed everything and made core design decisions | Code under `Apache-2.0` (OSI); full tool & human decision disclosure |
| **Mathlib / Lean Zulip** | Hand-written community messages; explicit `LLM-generated` labeling if any helper lemma is later submitted as a Mathlib PR | Zero Mathlib dependency here; any future upstream PR will follow Mathlib AI labeling rules |

## Transcript & Redaction Notice

Session prompt/execution artifacts are archived locally by the author after redacting any local machine paths, credentials, tokens, or private identifiers; no unredacted personal data or secrets are committed to this repository.
