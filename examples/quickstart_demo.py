# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Zero-dependency quickstart demo reproducing headline exact witnesses
using Python standard library arithmetic (`fractions.Fraction`) only."""

from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from reference.oracle import bjorck_exact_cardinality, verify_exact_bundle_oracle  # noqa: E402


def verify_mcisqls7_point(p: int, q: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    d = p * p + 7 * q * q
    a = Fraction(2 * q * (p - q), d)
    b = Fraction(2 * q * (p + 3 * q), d)
    c = Fraction(p * p - q * q, d)
    assert 3 * a * a + b * b + c * c == Fraction(1)
    assert b * c - a * (b + c) - a * a == Fraction(0)
    return a, b, c, Fraction(d)


def main() -> int:
    print("Quantum Latin Spectrum Frontier (0TH-2026-020) — Zero-Dependency Quickstart Demo")
    print("=" * 78)

    ew = json.loads((ROOT / "data" / "exact_witnesses.json").read_text(encoding="utf-8"))
    bp = ew["bjorck_paley"]

    # 1. Deterministic Cyclic-Venn Bjorck C_23 -> exact QLS(23, 528) (closes all v >= 12)
    c23 = bjorck_exact_cardinality(23, bp["p23_cyclic_venn"]["perm"], conj=True)
    assert c23 == 528, f"Expected 528, got {c23}"
    print(f"[1/3] Bjorck C_23 deterministic cyclic-Venn cardinality: {c23} / 529 (EXACT; closes v >= 12)")

    # 2. Exact rational MCISQLS(7)(t) curve at t = 3 (1/4 Z), 5/2, and -7/3
    for p, q in ((3, 1), (5, 2), (-7, 3)):
        a, b, c, _ = verify_mcisqls7_point(p, q)
        print(f"[2/3] MCISQLS(7)({p}/{q}): (a,b,c)=({a}, {b}, {c}) | exact unit norm & orthogonality PASS")

    # 3. Full stdlib Fraction oracle audit over exact_witnesses.json
    summary = verify_exact_bundle_oracle()
    assert summary["all_passed"] is True
    print(f"[3/3] Full zero-dependency Fraction oracle verified: {summary}")
    print("ALL QUICKSTART CHECKS PASSED (zero third-party dependencies).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
