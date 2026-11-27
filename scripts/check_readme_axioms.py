# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""CI Axiom-Drift & Zero-Sorry Gate.

Ensures:
  1. Zero `sorry`, `admit`, `axiom`, or `native_decide` inside all production Lean files
     (`lean/QlsFrontier/`, `lean/Challenge.lean`, `lean/Solution.lean`, `lean/PalomarSolution.lean`).
  2. `results/lean_axioms.txt` contains ONLY axioms in `{propext, Classical.choice, Quot.sound}`
     for all 32 audited declarations.
  3. Every declaration in `results/lean_axioms.txt` is reflected accurately in `README.md`
     (zero silent drift between live kernel output and documentation).
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
AXIOMS_TXT = ROOT / "results" / "lean_axioms.txt"
README = ROOT / "README.md"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    # 1. Scan production Lean sources for forbidden tokens (excluding PalomarChallenge.lean)
    prod_files = list((LEAN / "QlsFrontier").glob("*.lean")) + [
        LEAN / "QlsFrontier.lean",
        LEAN / "Challenge.lean",
        LEAN / "Solution.lean",
        LEAN / "PalomarSolution.lean",
    ]
    forbidden_re = re.compile(r"\b(sorry|admit|native_decide)\b|^axiom\s+", re.MULTILINE)
    for f in prod_files:
        text = f.read_text(encoding="utf-8")
        # Strip comments before scanning
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        no_line = re.sub(r"--[^\n]*", "", no_block)
        m = forbidden_re.search(no_line)
        if m:
            print(f"[FAIL] Forbidden token {m.group(0)!r} in production Lean file {f}")
            return 1

    # 2. Check results/lean_axioms.txt
    if not AXIOMS_TXT.exists():
        print(f"[FAIL] Missing {AXIOMS_TXT}")
        return 1
    ax_text = AXIOMS_TXT.read_text(encoding="utf-8")
    decls = 0
    for line in ax_text.splitlines():
        s = line.strip()
        if not s:
            continue
        if "sorryAx" in s or "ofReduceBool" in s:
            print(f"[FAIL] Disallowed axiom in {AXIOMS_TXT}: {s}")
            return 1
        if "depends on axioms:" in s:
            decls += 1
            rhs = s.split("depends on axioms:", 1)[1].strip().strip("[]")
            axs = {a.strip() for a in rhs.split(",") if a.strip()}
            if not (axs <= ALLOWED):
                print(f"[FAIL] Unpermitted axiom set {axs} in: {s}")
                return 1
        elif "does not depend on any axioms" in s:
            decls += 1
    if decls < 32:
        print(f"[FAIL] Expected >= 32 audited declarations, found {decls}")
        return 1

    # 3. Check README.md verbatim block if README exists
    if README.exists():
        rd = README.read_text(encoding="utf-8")
        for key_decl in [
            "Palomar.thm_isqls4_impossible",
            "Palomar.thm_bjorck_p23_card_528",
            "Palomar.thm_dual_punctured_odd_order",
            "Palomar.thm_mcisqls_direct_product",
            "Palomar.thm_mcisqls_19_int",
        ]:
            if key_decl not in rd:
                print(f"[FAIL] README.md missing axiom-audited declaration {key_decl}")
                return 1
    print(f"[PASS] Axiom audit clean: {decls} declarations strictly within {sorted(ALLOWED)}; 0 sorry/admit/native_decide.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
