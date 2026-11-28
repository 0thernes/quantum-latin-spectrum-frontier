# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Surgical Python Mutation-Testing Harness for `reference/oracle.py` (Build Standard B06).

Applies 10 surgical semantic mutations to temporary isolated copies of `reference/oracle.py`
loaded via `importlib.util.spec_from_file_location` (never mutating repo files on disk and using
zero dynamic `eval`/`exec` calls) and verifies that `verify_exact_bundle_oracle()` kills 10/10
mutants with an AssertionError or ValueError.
"""
from __future__ import annotations

import importlib.util
import json
import pathlib
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ORACLE_PATH = ROOT / "reference" / "oracle.py"

MUTANTS: list[tuple[str, str, str]] = [
    ("M01_qsqrt_mul_sign", "self.a * o.a + self.d * self.b * o.b", "self.a * o.a - self.d * self.b * o.b"),
    ("M02_biquad610_coeff", "15 * self.c15 * o.c15", "14 * self.c15 * o.c15"),
    ("M03_biquad2113_coeff", "226 * self.c3 * o.c3", "225 * self.c3 * o.c3"),
    ("M04_zeta6_conj_sign", "Zeta6(self.a + self.b, -self.b)", "Zeta6(self.a - self.b, -self.b)"),
    ("M05_paley_autocorr_target", "(m + 1, m + 1, m + 1, m)", "(m + 1, m + 1, m, m)"),
    ("M06_bjorck_exp_shift", "exps = [in_S[(perm[r] - j) % p] - in_S[(r - i) % p]", "exps = [in_S[(perm[r] - j) % p] + in_S[(r - i) % p]"),
    ("M07_mc16_eps8_sign", "sgn = -1 if d == d2_idx else 1", "sgn = 1 if d == d2_idx else 1"),
    ("M08_mc16_norm_target", "Fraction(101700)", "Fraction(101701)"),
    ("M09_wr_pythagorean", "eps, phi = Fraction(5, 13), Fraction(12, 13)", "eps, phi = Fraction(5, 13), Fraction(11, 13)"),
    ("M10_mc8_eps4_sign", "sgn = -1 if d == d2_idx else 1", "sgn = 1 if d == d2_idx else 1"),
    ("M11_mc13_cubic_coeff", "p0 + 13 * p3 + 143 * p4", "p0 + 13 * p3 + 142 * p4"),
    ("M12_mc23_zsqrt2_scale", "QSqrt(Fraction(a, 23), Fraction(b, 23), 2)", "QSqrt(Fraction(a, 24), Fraction(b, 23), 2)"),
]


def run_mutant(src: str, name: str, old: str, new: str, occurrence: int = 0) -> bool:
    parts = src.split(old)
    assert len(parts) > occurrence + 1, f"Mutant {name}: target snippet not found"
    mutated = old.join(parts[: occurrence + 1]) + new + old.join(parts[occurrence + 1 :])
    mod_name = f"oracle_mut_{name}"
    with tempfile.TemporaryDirectory() as td:
        tmp_py = pathlib.Path(td) / f"{mod_name}.py"
        tmp_py.write_text(mutated, encoding="utf-8", newline="\n")
        spec = importlib.util.spec_from_file_location(mod_name, tmp_py)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        try:
            spec.loader.exec_module(mod)
            mod.ROOT = ROOT
            mod.EXACT_JSON = ROOT / "data" / "exact_witnesses.json"
            mod.verify_exact_bundle_oracle()
            return False  # SURVIVED!
        except (AssertionError, ValueError):
            return True  # KILLED!
        finally:
            sys.modules.pop(mod_name, None)


def main() -> int:
    src = ORACLE_PATH.read_text(encoding="utf-8")
    killed = 0
    results: list[dict[str, str | bool]] = []
    for name, old, new in MUTANTS:
        occ = 1 if name == "M10_mc8_eps4_sign" else 0
        was_killed = run_mutant(src, name, old, new, occurrence=occ)
        if was_killed:
            killed += 1
        results.append({"mutant": name, "killed": was_killed})
    out = {
        "target": "reference/oracle.py",
        "mutants_killed": killed,
        "mutants_total": len(MUTANTS),
        "all_killed": killed == len(MUTANTS),
        "details": results,
    }
    print(json.dumps(out, indent=2))
    return 0 if killed == len(MUTANTS) else 1


if __name__ == "__main__":
    sys.exit(main())
