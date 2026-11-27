<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification & Security Threat Model

## Assets Protected
1. **Mathematical Soundness** of the 22 Lean 4.35.0 headline theorems and exact symbolic witnesses.
2. **Epistemic Integrity** separating `[LEAN-6K]` / `[EXACT-COMP]` proofs from `[NUMERICAL]` evidence and classical simulations.
3. **Supply-Chain & Artifact Provenance** for frozen PDFs, arXiv tarballs, JSON datasets, and vendored MIT code.
4. **Browser Safety** of the static GitHub Pages interactive site (`docs/site/`).

## Threat Scenarios & Mitigations

| Threat | Mitigation | Verification Gate |
| :--- | :--- | :--- |
| `sorry`, `admit`, custom `axiom`, or `native_decide` smuggled into Lean proof | Zero-Mathlib strict compilation + `#print axioms` audit + 6 independent kernels | CI `lean-6kernel` + negative tamper test injecting `sorry` & `bogus_ci_axiom` |
| Vacuous theorem definitions (false premises) | Explicit positive witness constructions (`NonVacuity.lean`) + 6 negative refutations (`AdversarialTests.lean`) | Audited inside `VerifyAxioms.lean` & `Palomar.thm_adversarial_boundary_checks` |
| README / Paper drift from Lean kernel axioms | Automated verbatim diff between `results/lean_axioms.txt` and `README.md` | `scripts/check_readme_axioms.py` in CI |
| Subtle compiler UB / integer overflow in native verifiers | x86-64 128-bit `imul`/`adc` kernel + C11 `-Werror -Wconversion -Wshadow` + ASan/UBSan + 100k fuzz + 72/72 mutation kill + `#![forbid(unsafe_code)]` Rust + Zig | CI `native-asm-c11-cpp20-zig` & `rust-matrix` |
| Floating-point noise inflating numerical ray counts | Explicit Hermitian projective overlap check with $\min\sin\theta > 0.05$ + strict isolation in `data/numerical_frontier.json` | `tests/test_all.py` + `ERRATA.md` |
| Fabricated or wrong-paper citations | Live batched arXiv Atom + Crossref REST verification checking HTTP status, title/author parity, and retraction notices | `scripts/verify_citations.py` + `results/citation_audit.json` |
| Post-hoc artifact tampering | LF-normalized SHA-256 manifests + DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin `.ots` + GitHub SLSA provenance attestation | `scripts/stamp_timestamps.py --verify --negative-test` + CI |
| XSS / supply-chain injection on GitHub Pages | Strict CSP (`default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self'; base-uri 'none'`), zero inline scripts/styles, zero external CDNs | Hardening checks `H0801`–`H0835` |
