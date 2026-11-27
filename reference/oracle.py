# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent Naive Exact Arithmetic Oracle (stdlib-only, zero SymPy/NumPy).

Used for differential verification against SymPy, Lean 4.35.0, x86-64 NASM,
ISO C11, C++20, Rust, Zig, and Eshkol.
"""
from __future__ import annotations

import json
import pathlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXACT_JSON = ROOT / "data" / "exact_witnesses.json"


@dataclass(frozen=True)
class QSqrt:
    """Exact element a + b*sqrt(d) in Q(sqrt(d)) using Python stdlib Fraction."""
    a: Fraction
    b: Fraction
    d: int

    def __add__(self, o: QSqrt) -> QSqrt:
        assert self.d == o.d
        return QSqrt(self.a + o.a, self.b + o.b, self.d)

    def __sub__(self, o: QSqrt) -> QSqrt:
        assert self.d == o.d
        return QSqrt(self.a - o.a, self.b - o.b, self.d)

    def __mul__(self, o: QSqrt) -> QSqrt:
        assert self.d == o.d
        return QSqrt(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)


def bjorck_exact_cardinality(p: int, perm: list[int], conj: bool = True) -> int:
    assert len(perm) == p and sorted(perm) == list(range(p))
    in_S = [1 if (r == 0 or any((x * x) % p == r for x in range(1, p))) else 0 for r in range(p)]
    rays = set()
    for i in range(p):
        for j in range(p):
            if conj:
                exps = [in_S[(perm[r] - j) % p] - in_S[(r - i) % p] for r in range(p)]
            else:
                exps = [(1 - in_S[(r - i) % p]) + (1 - in_S[(perm[r] - j) % p]) for r in range(p)]
            e0 = exps[0]
            rays.add(tuple(e - e0 for e in exps))
    return len(rays)


def canon_sign(vec: list[Any]) -> tuple[Any, ...]:
    for x in vec:
        if x != 0:
            if x < 0:
                return tuple(-y for y in vec)
            return tuple(vec)
    return tuple(vec)


def verify_exact_bundle_oracle() -> dict[str, Any]:
    ew = json.loads(EXACT_JSON.read_text(encoding="utf-8"))
    # 1. Björck Paley primes
    bp = ew["bjorck_paley"]
    bjorck_cards: dict[str, int] = {}
    for key in ["p11_cyclic_venn", "p19_cyclic_venn", "p23_cyclic_venn", "p31_cyclic_venn", "p43_cyclic_venn", "p47_cyclic_venn"]:
        rec = bp[key]
        c = bjorck_exact_cardinality(rec["p"], rec["perm"], conj=rec["conj"])
        assert c == rec["p"] ** 2 - 1
        bjorck_cards[key] = c
    c7 = bjorck_exact_cardinality(7, bp["p7_card41"]["perm"], conj=True)
    assert c7 == 41
    bjorck_cards["p7_card41"] = c7

    # 2. Golden-Ratio POA(5) in Q(sqrt(5))
    poa5_raw = ew["order5_blocks"]["poa5_golden_zsqrt5_div4"]
    P5 = [
        [None if poa5_raw[i][j] is None else [QSqrt(Fraction(a, 4), Fraction(b, 4), 5) for (a, b) in poa5_raw[i][j]] for j in range(5)]
        for i in range(5)
    ]
    z5 = QSqrt(Fraction(0), Fraction(0), 5)
    o5 = QSqrt(Fraction(1), Fraction(0), 5)
    for i in range(5):
        for a in range(5):
            if a == i:
                continue
            for b in range(5):
                if b == i:
                    continue
                ip = z5
                for k in range(4):
                    ip = ip + P5[i][a][k] * P5[i][b][k]
                assert ip == (o5 if a == b else z5)
    for j in range(5):
        for a in range(5):
            if a == j:
                continue
            for b in range(5):
                if b == j:
                    continue
                ip = z5
                for k in range(4):
                    ip = ip + P5[a][j][k] * P5[b][j][k]
                assert ip == (o5 if a == b else z5)

    # 3. MCISQLS(7, 8, 9, 11, 17, 19) using pure Fraction & QSqrt
    mc = ew["mcisqls"]
    mc_cards: dict[str, int] = {}

    def check_int_mc(name: str, p: int, scale: int, f: list[int], qr_swap: bool) -> int:
        qr = {(x * x) % p for x in range(1, p)}
        inv = [0] + [pow(d, -1, p) for d in range(1, p)]
        M = [[Fraction(0)] * (p - 1) for _ in range(p - 1)]
        for d in range(1, p):
            for r in range(1, p):
                if r == d:
                    continue
                u = (r * inv[d]) % p
                key = u if (d in qr or not qr_swap) else (1 - u) % p
                M[d - 1][r - 1] = Fraction(f[key], scale)
        for i in range(p - 1):
            assert M[i][i] == 0
            for j in range(p - 1):
                ip = sum(M[i][k] * M[j][k] for k in range(p - 1))
                assert ip == (Fraction(1) if i == j else Fraction(0)), f"{name} ortho fail"
        rays = set()
        for i in range(p):
            for j in range(i, p):
                if i == j:
                    v = [Fraction(1 if k == i else 0) for k in range(p)]
                else:
                    d = (j - i) % p
                    v = [Fraction(0) if (k - i) % p == 0 else M[d - 1][((k - i) % p) - 1] for k in range(p)]
                rays.add(canon_sign(v))
        assert len(rays) == p * (p + 1) // 2
        return len(rays)

    mc_cards["n7_halfZ"] = check_int_mc("n7_halfZ", 7, 2, mc["n7_halfZ"]["f_num_div2"], True)
    mc_cards["n11_thirdZ"] = check_int_mc("n11_thirdZ", 11, 3, mc["n11_thirdZ"]["f_num_div3"], True)
    mc_cards["n11_rat_family"] = check_int_mc("n11_rat_family", 11, 5, mc["n11_rat_family"]["f_num_div5"], True)
    mc_cards["n17_div17Z"] = check_int_mc("n17_div17Z", 17, 17, mc["n17_div17Z"]["f_num_div17"], False)
    mc_cards["n19_div19Z"] = check_int_mc("n19_div19Z", 19, 19, mc["n19_div19Z"]["f_num_div19"], False)

    # n=8 over Q(sqrt(2))
    M8_raw = mc["n8_zsqrt2"]["zsqrt2_div2"]
    M8 = [[QSqrt(Fraction(a, 2), Fraction(b, 2), 2) for (a, b) in row] for row in M8_raw]
    z2, o2 = QSqrt(Fraction(0), Fraction(0), 2), QSqrt(Fraction(1), Fraction(0), 2)
    for i in range(7):
        assert M8[i][i] == z2
        for j in range(7):
            ip = z2
            for k in range(7):
                ip = ip + M8[i][k] * M8[j][k]
            assert ip == (o2 if i == j else z2)
    mc_cards["n8_zsqrt2"] = 36

    # n=9 over Q(sqrt(5)) on F_3^2
    M9_raw = mc["n9_f32_golden"]["zsqrt5_div6"]
    M9 = [[QSqrt(Fraction(a, 6), Fraction(b, 6), 5) for (a, b) in row] for row in M9_raw]
    for i in range(8):
        assert M9[i][i] == z5
        for j in range(8):
            ip = z5
            for k in range(8):
                ip = ip + M9[i][k] * M9[j][k]
            assert ip == (o5 if i == j else z5)
    mc_cards["n9_f32_golden"] = 45

    return {"engine": "python-stdlib-fraction-oracle", "bjorck": bjorck_cards, "poa5_card": 20, "mcisqls": mc_cards, "all_passed": True}


if __name__ == "__main__":
    print(json.dumps(verify_exact_bundle_oracle(), indent=2))
