<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Literature Search and Prior-Art Audit Log (`docs/LITERATURE_SEARCH_LOG.md`)

Recorded per Playbook v1.3 Checklist Item 15 ("Literature search logged with dates") to prevent accidental rediscovery and document exact scope boundaries relative to prior art.

## Search Log

| Date (UTC) | Database / API | Query / Scope | Key Records Inspected | Novelty / Prior-Art Boundary |
| :--- | :--- | :--- | :--- | :--- |
| 2026-11-26 | arXiv API (`quant-ph`, `math.CO`) | `"quantum Latin square" AND cardinality` | `arXiv:2106.02967` (Paczos et al. 2021), `arXiv:2605.15540` (Xu 2026a), `arXiv:2607.11800` (Xu 2026b), `arXiv:2607.19969` (Zhang, Lv & Cao 2026), `arXiv:2608.12607` (Das & Kumar 2026) | Zhang, Lv & Cao (`2607.19969`) left `87` open cases for `v >= 8` (`v=23: {528}`, `v=9: 13`, `v=11: 73`) and `19` open cases at `v=7`. Das & Kumar (`2608.12607`) closed `QLS(6, 29)` using `POA(6, 28)`, which we explicitly credit, re-verify symbolically, and combine with our new rational rotation `W_R` and order-5 blocks to close `v=11`. |
| 2026-11-26 | arXiv API (`quant-ph`, `math.CO`) | `"symmetric quantum Latin" OR "idempotent" OR "MCISQLS"` | `arXiv:2609.24653` (Zhang & Cao, Sep 2026) | Zhang & Cao (`2609.24653`) constructed `MCISQLS(n)` exclusively for `n = 2 (mod 4)` (`n >= 6`), left all `n = 0, 1, 3 (mod 4)` open, and restricted Lemma 4.5 (direct product) to odd multipliers. No prior construction for `n = 0, 1, 3 (mod 4)` or `ISQLS(4)` non-existence proof found. |
| 2026-11-26 | arXiv API (`quant-ph`) | `"orthogonal quantum Latin" AND "maximal cardinality"` | `arXiv:1804.04042` (Musto & Vicary 2019), `arXiv:2104.05122` (Rather et al. 2022), `arXiv:2609.29070` (Lv, Zhang & Cao, Sep 2026) | Smallest published `MCOQLS(d)` sits at `d = 64` (`2609.29070`); our work explicitly leaves `MCOQLS(d < 64)` open. |
| 2026-11-26 | Crossref REST API + Complex Hadamard Catalog | Complex Hadamard matrices `C_p` (Björck) and `P_7(0) = BH(7, 6)` (Petrescu) | Björck (1990) `10.1007/978-94-009-0665-5_10`, Petrescu (1997 UCLA PhD), Tadej & Życzkowski (2006) `10.1007/s11080-006-8220-2` | Björck `C_p` and Petrescu `P_7(0)` are explicitly cited classical building blocks; our contributions are the non-cyclotomic modular invariant proof for `p >= 7`, deterministic Cyclic-Venn permutation hitting `p^2 - 1` (`528` at `p = 23`), and formal Lean 4.35.0 verification. |
| 2026-11-27 | Crossref + Retraction Watch metadata (`scripts/verify_citations.py`) | Automated live verification of all 13 BibTeX entries (`paper/references.bib`) | `results/citation_audit.json` | 13/13 citations resolved cleanly with title/author cross-check and 0 retraction flags. |
