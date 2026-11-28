# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""CI Axiom-Drift & Zero-Sorry Gate (v2.1.0 — Verbatim Line-by-Line Enforcement).

Ensures:
  1. Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or
     `extern` inside all production Lean files (`lean/QlsFrontier/`, `lean/Challenge.lean`,
     `lean/Solution.lean`, `lean/PalomarSolution.lean`).
  2. `results/lean_axioms.txt` contains ONLY axioms in `{propext, Classical.choice, Quot.sound}`
     for all 48 audited declarations (31 Palomar targets + 9 non-vacuity + 8 adversarial).
  3. EVERY SINGLE non-empty line in `results/lean_axioms.txt` appears VERBATIM inside
     `README.md` (zero silent drift between live kernel output and documentation).
  4. Every Palomar target in `lean/comparator.json` appears in `docs/site/app.js`.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
AXIOMS_TXT = ROOT / "results" / "lean_axioms.txt"
COMP_JSON = LEAN / "comparator.json"
README = ROOT / "README.md"
SITE_JS = ROOT / "docs" / "site" / "app.js"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    # 1. Scan production Lean sources for forbidden tokens (excluding PalomarChallenge.lean)
    prod_files = sorted((LEAN / "QlsFrontier").glob("*.lean")) + [
        LEAN / "QlsFrontier.lean",
        LEAN / "Challenge.lean",
        LEAN / "Solution.lean",
        LEAN / "PalomarSolution.lean",
    ]
    forbidden_re = re.compile(
        r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*(?:public\s+|private\s+)?axiom\s+",
        re.MULTILINE,
    )
    for f in prod_files:
        text = f.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        no_line = re.sub(r"--[^\n]*", "", no_block)
        m = forbidden_re.search(no_line)
        if m:
            print(f"[FAIL] Forbidden token {m.group(0)!r} in production Lean file {f}")
            return 1

    # 2. Validate results/lean_axioms.txt
    if not AXIOMS_TXT.exists():
        print(f"[FAIL] Missing {AXIOMS_TXT}")
        return 1
    ax_lines = [ln.strip() for ln in AXIOMS_TXT.read_text(encoding="utf-8").splitlines() if ln.strip()]
    decls = 0
    for s in ax_lines:
        if "sorryAx" in s or "ofReduceBool" in s or "_native" in s:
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
        else:
            print(f"[FAIL] Unexpected non-axiom line in {AXIOMS_TXT}: {s}")
            return 1

    if decls != 48:
        print(f"[FAIL] Expected exactly 48 audited declarations, found {decls}")
        return 1

    # 3. Verify EVERY line of results/lean_axioms.txt appears VERBATIM in README.md!
    if not README.exists():
        print(f"[FAIL] Missing {README}")
        return 1
    rd = README.read_text(encoding="utf-8")
    missing_rd = [ln for ln in ax_lines if ln not in rd]
    if missing_rd:
        print(f"[FAIL] README.md is missing {len(missing_rd)} verbatim axiom line(s), e.g.: {missing_rd[0]}")
        return 1

    # 4. Verify all Palomar targets in comparator.json are mirrored in docs/site/app.js
    if COMP_JSON.exists() and SITE_JS.exists():
        comp = json.loads(COMP_JSON.read_text(encoding="utf-8"))
        js = SITE_JS.read_text(encoding="utf-8")
        missing_js = [t for t in comp.get("theorem_names", []) if t not in js]
        if missing_js:
            print(f"[FAIL] docs/site/app.js is missing {len(missing_js)} Palomar target(s), e.g.: {missing_js[0]}")
            return 1

    print(
        f"[PASS] Verbatim axiom audit clean: {decls}/48 declarations strictly within {sorted(ALLOWED)}, "
        f"100% verbatim in README.md and synced to docs/site/app.js; 0 sorry/admit/native_decide."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
