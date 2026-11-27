<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Cold-Start Replication Guide

Every proof, certificate, figure, compiled verifier, and PDF artifact in this repository can be reproduced from a clean clone without secrets, credentials, or external GPUs.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- **Python 3.11+** with `sympy`, `numpy`, `scipy` (note: `reference/oracle.py`, `examples/quickstart_demo.py`, and `tests/test_all.py` require **zero** external packages!)
- **Rust (`rustc`/`cargo`)**, **Zig**, **GCC / G++ (C11 / C++20)**, **NASM (x86-64)**, **Node.js 18+** (for vendored Moonlab WASM)
- **Tectonic** (for compiling `paper/main.tex` to PDF)
- **Optional:** Eshkol (`eshkol-run`) for running `eshkol/qls_frontier.esk`

## Step-by-Step Verification

1. **Exact Symbolic Witness Generation & Spectrum Closure Ledger:**
   ```bash
   python python/export_exact_witnesses.py
   python python/verify_complete_spectrum_v_ge_8.py
   python python/export_numerical_frontier.py
   ```
2. **Lean 4.35.0 Proofs + Axiom Audit + Fresh Kernel Replay:**
   ```bash
   cd lean
   lake build
   lake build PalomarChallenge
   lake env lean VerifyAxioms.lean > ../results/lean_axioms.txt
   lake env leanchecker --fresh PalomarSolution
   # On Linux with bubblewrap + 6-kernel comparator installed:
   lake check --paranoid
   lake comparator --config comparator.json --paranoid
   ```
3. **Polyglot Native Verifiers (ASM, C11, C++20, Rust, Zig):**
   ```bash
   (cd asm && make test)
   (cd c && make test)
   (cd cpp && make test)
   (cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release)
   (cd zig && zig test verify_qls.zig && zig run verify_qls.zig)
   ```
4. **Classical Quantum-Stack Stages (Moonlab, QGTL, QRNG, Eshkol):**
   ```bash
   (cd stack && node qls_moonlab.cjs)
   (cd stack && gcc -std=gnu11 -O2 -I ../third_party/qgtl/include -I ../third_party/qgtl/stub ../third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c qls_qgtl.c -o qls_qgtl -lm && ./qls_qgtl)
   (cd stack && gcc -std=c11 -O2 -Wall -Wextra -Werror qls_qrng.c -o qls_qrng && ./qls_qrng)
   eshkol-run -r eshkol/qls_frontier.esk
   ```
5. **Differential Test Suite, Live Citation Audit, Vector Figures, and Paper PDF:**
   ```bash
   python examples/quickstart_demo.py
   python tests/test_all.py
   python scripts/check_readme_axioms.py
   python scripts/verify_citations.py
   python scripts/generate_figures.py
   cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates
   ```
6. **Cryptographic Integrity Check:**
   ```bash
   sha256sum -c data/MANIFEST.sha256
   sha256sum -c MANIFEST.sha256
   python scripts/stamp_timestamps.py --verify --negative-test
   ```

## Recorded Independent & Clean-Room Replications

| Date (UTC) | Environment | Scope Verified | Outcome |
| :--- | :--- | :--- | :--- |
| 2026-11-27 | Windows 11 x86-64 (Lean 4.35.0, GCC, NASM, Rust, Zig 0.17, Eshkol v1.3.6, Node 22, Python 3.12, Tectonic) | Full 11-engine verification, zero-warning PDF, clean-room arXiv tarball, 3×1,000 hardening cycles | PASS (0 warnings, 0 sorry) |
| 2026-11-27 | GitHub Actions `ubuntu-latest` / `macos-latest` / `windows-latest` | 6-kernel Palomar comparator (`--paranoid`) + negative tamper gate + ASan/UBSan + Rust matrix + SLSA provenance | Verified in live CI |
