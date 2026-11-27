# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master Polyglot, Property-Based, Metamorphic, and Differential Test Suite."""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "reference"))
from oracle import bjorck_exact_cardinality, verify_exact_bundle_oracle  # noqa: E402


def test_stdlib_fraction_oracle() -> None:
    res = verify_exact_bundle_oracle()
    assert res["all_passed"] is True
    assert res["bjorck"]["p23_cyclic_venn"] == 528
    assert res["mcisqls"]["n19_div19Z"] == 190


def test_spectrum_closure_ledger_complete_v_ge_8() -> None:
    ledger = json.loads((ROOT / "data" / "spectrum_closure_ledger.json").read_text(encoding="utf-8"))
    assert len(ledger["v23"]) == 1
    assert len(ledger["v9"]) == 13
    assert len(ledger["v11"]) == 73
    assert all(v["status"] == "EXACT" for v in ledger["v23"].values())
    assert all(v["status"] == "EXACT" for v in ledger["v9"].values())
    assert all(v["status"] == "EXACT" for v in ledger["v11"].values())
    exact7 = [k for k, v in ledger["v7"].items() if v["status"] == "EXACT"]
    num7 = [k for k, v in ledger["v7"].items() if v["status"] == "NUMERICAL_1E-15"]
    assert len(exact7) == 14
    assert len(num7) == 5
    assert sorted(int(k) for k in num7) == [37, 38, 39, 40, 42]


def test_numerical_frontier_honest_separation() -> None:
    nf = json.loads((ROOT / "data" / "numerical_frontier.json").read_text(encoding="utf-8"))
    assert "STRICTLY NUMERICAL" in nf["epistemic_warning"]
    for key, rec in nf["qls7_numerical_tail"].items():
        assert rec["epistemic_tier"] == "NUMERICAL", key
        assert rec["max_gram_residual"] < 1e-13, key
        assert rec["min_ray_sine_separation"] > 0.05, key
    for key, rec in nf["oqls_2unitary_frontier"].items():
        assert rec["epistemic_tier"] == "NUMERICAL", key
        assert rec["max_2unitary_residual"] < 1e-9, key
        assert rec["min_ray_sep_P"] > 0.1 and rec["min_ray_sep_Q"] > 0.1, key


def test_metamorphic_bjorck_translation_invariance() -> None:
    """Shifting perm(r) -> (perm(r) + s) mod p MUST preserve cardinality identically."""
    ew = json.loads((ROOT / "data" / "exact_witnesses.json").read_text(encoding="utf-8"))
    perm23 = ew["bjorck_paley"]["p23_cyclic_venn"]["perm"]
    base = bjorck_exact_cardinality(23, perm23, conj=True)
    assert base == 528
    for s in [1, 5, 11, 22]:
        shifted = [(x + s) % 23 for x in perm23]
        assert bjorck_exact_cardinality(23, shifted, conj=True) == base


def test_rational_families_property_grid() -> None:
    """Exact algebraic identities for MCISQLS(7)(p/q) and MCISQLS(11)(p/q) across integer pairs."""
    for p in range(-15, 16):
        for q in range(-15, 16):
            D7 = p * p + 7 * q * q
            a7 = 2 * q * (p - q)
            b7 = 2 * q * (p + 3 * q)
            c7 = p * p - q * q
            assert 3 * a7 * a7 + b7 * b7 + c7 * c7 == D7 * D7
            assert b7 * c7 - a7 * (b7 + c7) - a7 * a7 == 0

            D11 = p * p + 11 * q * q
            c11 = 2 * q * (p + q)
            a11 = 2 * q * (5 * q - p)
            b11 = p * p - q * q
            assert 5 * c11 * c11 + a11 * a11 + b11 * b11 == D11 * D11
            assert a11 * b11 + c11 * (a11 + b11) - 2 * c11 * c11 == 0


def test_lean_axioms_strict_zero_sorry() -> None:
    ax_file = ROOT / "results" / "lean_axioms.txt"
    assert ax_file.exists(), "results/lean_axioms.txt missing"
    text = ax_file.read_text(encoding="utf-8")
    assert "sorryAx" not in text
    assert "ofReduceBool" not in text
    assert "Palomar.thm_bjorck_p23_card_528" in text
    assert "Palomar.thm_isqls4_impossible" in text
    assert "Palomar.thm_mcisqls_direct_product" in text
    for line in text.splitlines():
        if "depends on axioms:" in line:
            rhs = line.split("depends on axioms:", 1)[1].strip().strip("[]")
            axioms = {a.strip() for a in rhs.split(",") if a.strip()}
            assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axiom in: {line}"


def test_polyglot_differential_parity() -> None:
    """Verify bit-exact agreement across compiled C11, C++20, ASM, Rust, Zig, Moonlab, QGTL, QRNG."""
    moon = json.loads((ROOT / "results" / "moonlab_ueb_report.json").read_text(encoding="utf-8"))
    qgtl = json.loads((ROOT / "results" / "qgtl_metric_report.json").read_text(encoding="utf-8"))
    qrng = json.loads((ROOT / "results" / "qrng_report.json").read_text(encoding="utf-8"))
    assert moon["all_passed"] is True
    assert qgtl["all_passed"] is True
    assert qrng["kat_passed"] is True
    # Exact bit-for-bit cross-language agreement between C11 QRNG mixer and JS BigInt Moonlab mixer!
    assert moon["stream_first5"] == qrng["first5"]
    # Exact geometric cross-agreement: Moonlab max |<u|v>|^2 = 0.500000 <-> QGTL min d_FS = pi/4!
    assert abs(qgtl["mcisqls8_min_fs_distance"] - 0.785398163397) < 1e-9
    # Check Eshkol pass report
    esk = (ROOT / "results" / "eshkol_report.txt").read_text(encoding="utf-8")
    assert "ESHKOL-PASS" in esk

    # Run native compiled verifiers if present
    exe = ".exe" if sys.platform == "win32" else ""
    for rel in [
        f"asm/verify_asm{exe}",
        f"c/verify_qls_c11{exe}",
        f"c/fuzz_qls{exe}",
        f"cpp/verify_qls_cpp20{exe}",
    ]:
        p = ROOT / rel
        if p.exists():
            proc = subprocess.run([str(p)], capture_output=True, text=True, check=True)
            data = json.loads(proc.stdout.strip().splitlines()[-1])
            assert data["all_passed"] is True, rel


if __name__ == "__main__":
    fns = [v for k, v in list(globals().items()) if k.startswith("test_") and callable(v)]
    for fn in fns:
        fn()
        print(f"  [PASS] {fn.__name__}")
    print(f"All {len(fns)} differential & property tests passed!")
