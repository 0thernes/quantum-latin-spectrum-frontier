# Security Policy

## Scope
This repository contains formal mathematical proofs (Lean 4.35.0), self-contained exact algebraic verifiers (x86-64 NASM, C11, C++20, safe Rust, Zig, Eshkol, Python), classical simulation scripts (Moonlab WASM, QGTL, QRNG mixers), and a static WCAG 2.2 AA GitHub Pages site (`docs/site/`) with strict Content Security Policy (CSP). It handles zero credentials, zero user PII, and exposes zero network services.

## Supported Versions
| Version | Supported |
| :--- | :--- |
| `1.0.x` | Yes |

## Reporting a Vulnerability or Proof-Soundness Defect
If you discover a soundness defect in any Lean 4 theorem statement, a memory-safety issue in the C11/C++20/ASM/QGTL native code, or a CSP/XSS defect in `docs/site/`, please report it via email to `0_0@0thernes.art` (or open a public issue on GitHub for mathematical errata). Expect an acknowledgment within 72 hours.
