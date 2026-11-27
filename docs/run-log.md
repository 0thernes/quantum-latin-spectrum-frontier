<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification & Hardening Run Log

| Timestamp (UTC) | Stage | Command / Artifact | Key Metrics & Result |
| :--- | :--- | :--- | :--- |
| 2026-11-26T20:45Z | Exact Witness Export | `python python/export_exact_witnesses.py` | Generated `data/exact_witnesses.json` (61.5 KiB); Björck $p \in \{7,11,19,23,31,43,47\}$, Petrescu `QLS(7,45)`, Golden `POA(5,20)`, Sparse `QLS(5,25)`, 7 exact `MCISQLS` orders (0 error) |
| 2026-11-26T21:05Z | Spectrum Closure Ledger | `python python/verify_complete_spectrum_v_ge_8.py` | Verified Das–Kumar `POA(6,28)` + rational rotation $W_R=(5/13,12/13)$; closed **87/87** for $v \ge 8$ (`v=23: 1/1`, `v=9: 13/13`, `v=11: 73/73`) + `14/19` exact at $v=7$ |
| 2026-11-26T21:15Z | Numerical Frontier Export | `python python/export_numerical_frontier.py` | Isolated $10^{-15}$ `QLS(7)` tail + projective-overlap-verified 2-unitary `OQLS` `(25,18)/81`, `(21,18)/81`, `(16,8)/64` strictly in `data/numerical_frontier.json` |
| 2026-11-26T21:35Z | Lean 4.35.0 Formal Suite | `lake build && lake build PalomarChallenge && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution` | 18 jobs, 0 errors, 0 warnings; 32/32 axioms strictly within `[propext, Classical.choice, Quot.sound]`; `leanchecker --fresh` exit 0 |
| 2026-11-26T21:50Z | Polyglot Native Engines | ASM + C11 + Fuzz + C++20 + Rust + Zig + Eshkol + Python | ALL PASS (0 compiler warnings, 100k fuzz, 72/72 mutants killed, `#![forbid(unsafe_code)]` Rust clippy clean, `ESHKOL-PASS`) |
| 2026-11-26T22:00Z | Tsotchke Classical Stack | Moonlab WASM + QGTL `diffgeo` + QRNG C11 | Moonlab 10/10 PASS ($\le 1.33\times 10^{-15}$), QGTL $450$ orth pairs / $d_{\mathrm{FS}}=\pi/4$ / $g_{tt}$ err $1.29\times 10^{-8}$, QRNG bit-exact C11/JS parity |
| 2026-11-27T06:28Z | Hardening Cycle 1 | `python scripts/harden_3x1000.py --cycle 1` | 828/1000 PASS; surfaced real defects (including `MustoVicary2016` DOI paper mismatch, `AGENTS.md` LLC phrase, `package_dist.py` local path, 1 TeX underfull, CSP/WCAG/Build Standard gaps) — all remediated |
| 2026-11-27T13:30Z | Hardening Cycles 2 & 3 | `python scripts/harden_3x1000.py --cycle 2` & `--cycle 3` | Recorded in `docs/reviews/cycle{2,3}_report.json` and `HARDENING_LOG.md` |
