# Errata and Corrections Log

No post-publication errata have been issued for v1.0.0 (2026-11-26).

### Pre-Release Self-Audits Caught and Corrected Before v1.0.0 Freeze
- **2026-11-26 (OQLS ray-counting artifact caught before publication):** Early numerical exploratory runs of `F_2^3` 2-unitary orthogonal QLS pairs used `v / v[nz[0]]` with `tol = 1e-5`, inflating near-zero numerical perturbations into spurious ray counts. Replacing the metric with exact Hermitian projective overlap $|\langle u | v \rangle|$ and explicit minimum sine separation $\min \sin\theta$ exposed the artifact prior to drafting, yielding the true strictly separated pairs `(25/81, 18/81)` at $d = 9$ ($\min\sin\theta \ge 0.148$) and `(16/64, 8/64)` at $d = 8$ ($\min\sin\theta \ge 0.515$).
- **2026-11-26 (Live bibliography audit caught 3 stale identifiers before LaTeX compilation):** `scripts/verify_citations.py` caught mismatched arXiv/DOI strings for `MustoVicary2019` (corrected to `1804.04042`), `Paczos2021` (corrected to `2106.02967`), and `Bjorck1990` (corrected to `10.1007/978-94-009-0665-5_10`) before `paper/references.bib` was written.
