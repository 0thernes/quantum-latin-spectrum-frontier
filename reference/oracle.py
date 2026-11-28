# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent Naive Exact Arithmetic Oracle (stdlib-only, zero SymPy/NumPy).

Used for differential verification against Lean 4.35.0, SymPy, x86-64 NASM,
ISO C11, C++20, Rust, Zig, and Eshkol. Every single metric returned is dynamically
computed from exact Fraction, QSqrt, QBiQuad, and Zeta6 arithmetic — zero hardcoded
pass values and zero floating-point rounding.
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

    def __neg__(self) -> QSqrt:
        return QSqrt(-self.a, -self.b, self.d)

    def __mul__(self, o: QSqrt) -> QSqrt:
        assert self.d == o.d
        return QSqrt(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)


@dataclass(frozen=True)
class QBiQuad6_10:
    """Exact element c0 + c6*sqrt(6) + c10*sqrt(10) + c15*sqrt(15) over Q."""
    c0: Fraction
    c6: Fraction
    c10: Fraction
    c15: Fraction

    def __add__(self, o: QBiQuad6_10) -> QBiQuad6_10:
        return QBiQuad6_10(self.c0 + o.c0, self.c6 + o.c6, self.c10 + o.c10, self.c15 + o.c15)

    def __neg__(self) -> QBiQuad6_10:
        return QBiQuad6_10(-self.c0, -self.c6, -self.c10, -self.c15)

    def __mul__(self, o: QBiQuad6_10) -> QBiQuad6_10:
        return QBiQuad6_10(
            self.c0 * o.c0 + 6 * self.c6 * o.c6 + 10 * self.c10 * o.c10 + 15 * self.c15 * o.c15,
            self.c0 * o.c6 + self.c6 * o.c0 + 5 * (self.c10 * o.c15 + self.c15 * o.c10),
            self.c0 * o.c10 + self.c10 * o.c0 + 3 * (self.c6 * o.c15 + self.c15 * o.c6),
            self.c0 * o.c15 + self.c15 * o.c0 + 2 * (self.c6 * o.c10 + self.c10 * o.c6),
        )


@dataclass(frozen=True)
class QBiQuad2_113:
    """Exact element c0 + c1*sqrt(2) + c2*sqrt(113) + c3*sqrt(226) over Q."""
    c0: Fraction
    c1: Fraction
    c2: Fraction
    c3: Fraction

    def __add__(self, o: QBiQuad2_113) -> QBiQuad2_113:
        return QBiQuad2_113(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2, self.c3 + o.c3)

    def __neg__(self) -> QBiQuad2_113:
        return QBiQuad2_113(-self.c0, -self.c1, -self.c2, -self.c3)

    def __mul__(self, o: QBiQuad2_113) -> QBiQuad2_113:
        return QBiQuad2_113(
            self.c0 * o.c0 + 2 * self.c1 * o.c1 + 113 * self.c2 * o.c2 + 226 * self.c3 * o.c3,
            self.c0 * o.c1 + self.c1 * o.c0 + 113 * (self.c2 * o.c3 + self.c3 * o.c2),
            self.c0 * o.c2 + self.c2 * o.c0 + 2 * (self.c1 * o.c3 + self.c3 * o.c1),
            self.c0 * o.c3 + self.c3 * o.c0 + self.c1 * o.c2 + self.c2 * o.c1,
        )


@dataclass(frozen=True)
class QCubic13:
    """Exact element c0 + c1*theta + c2*theta^2 in Q[theta]/(theta^3 - 11*theta^2 + 31*theta - 13)."""
    c0: Fraction
    c1: Fraction
    c2: Fraction

    def __add__(self, o: QCubic13) -> QCubic13:
        return QCubic13(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2)

    def __neg__(self) -> QCubic13:
        return QCubic13(-self.c0, -self.c1, -self.c2)

    def __mul__(self, o: QCubic13) -> QCubic13:
        p0 = self.c0 * o.c0
        p1 = self.c0 * o.c1 + self.c1 * o.c0
        p2 = self.c0 * o.c2 + self.c1 * o.c1 + self.c2 * o.c0
        p3 = self.c1 * o.c2 + self.c2 * o.c1
        p4 = self.c2 * o.c2
        return QCubic13(
            p0 + 13 * p3 + 143 * p4,
            p1 - 31 * p3 - 328 * p4,
            p2 + 11 * p3 + 90 * p4,
        )


@dataclass(frozen=True)
class Zeta6:
    """Exact Eisenstein integer a + b*eta_6 (eta_6^2 = eta_6 - 1)."""
    a: int
    b: int

    def conj(self) -> Zeta6:
        return Zeta6(self.a + self.b, -self.b)

    def __add__(self, o: Zeta6) -> Zeta6:
        return Zeta6(self.a + o.a, self.b + o.b)

    def __mul__(self, o: Zeta6) -> Zeta6:
        return Zeta6(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)


def zeta6_pow(k: int) -> Zeta6:
    tbl = [Zeta6(1, 0), Zeta6(0, 1), Zeta6(-1, 1), Zeta6(-1, 0), Zeta6(0, -1), Zeta6(1, -1)]
    return tbl[k % 6]


def paley_autocorrelation_check(p: int) -> bool:
    """Verify exact Paley autocorrelation counts (m+1, m+1, m+1, m) for all shifts d in 1..p-1."""
    assert p % 4 == 3
    m = (p - 3) // 4
    in_S = [1 if (r == 0 or any((x * x) % p == r for x in range(1, p))) else 0 for r in range(p)]
    for d in range(1, p):
        c11 = c10 = c01 = c00 = 0
        for r in range(p):
            a, b = in_S[r], in_S[(r + d) % p]
            if a and b:
                c11 += 1
            elif a and not b:
                c10 += 1
            elif not a and b:
                c01 += 1
            else:
                c00 += 1
        if (c11, c10, c01, c00) != (m + 1, m + 1, m + 1, m):
            return False
    return True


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


def canon_sign_zsqrt(vec: list[QSqrt]) -> tuple[Fraction, ...]:
    flat: list[Fraction] = []
    for z in vec:
        flat.extend([z.a, z.b])
    return canon_sign(flat)


def canon_sign_biquad(vec: list[QBiQuad2_113]) -> tuple[Fraction, ...]:
    flat: list[Fraction] = []
    for z in vec:
        flat.extend([z.c0, z.c1, z.c2, z.c3])
    return canon_sign(flat)


def canon_sign_biquad6_10(vec: list[QBiQuad6_10]) -> tuple[Fraction, ...]:
    flat: list[Fraction] = []
    for z in vec:
        flat.extend([z.c0, z.c6, z.c10, z.c15])
    return canon_sign(flat)


def canon_sign_cubic13(vec: list[QCubic13]) -> tuple[Fraction, ...]:
    flat: list[Fraction] = []
    for z in vec:
        flat.extend([z.c0, z.c1, z.c2])
    return canon_sign(flat)


def parse_qls5_25_entry(s: str) -> QBiQuad6_10:
    """Parse exact entry string of QLS(5, 25) into QBiQuad6_10 with zero floating point."""
    t = s.replace(" ", "")
    table: dict[str, QBiQuad6_10] = {
        "0": QBiQuad6_10(Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        "1": QBiQuad6_10(Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        "1/2": QBiQuad6_10(Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0)),
        "-1/2": QBiQuad6_10(Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(0)),
        "sqrt(6)/12": QBiQuad6_10(Fraction(0), Fraction(1, 12), Fraction(0), Fraction(0)),
        "-sqrt(6)/12": QBiQuad6_10(Fraction(0), Fraction(-1, 12), Fraction(0), Fraction(0)),
        "sqrt(6)/6": QBiQuad6_10(Fraction(0), Fraction(1, 6), Fraction(0), Fraction(0)),
        "-sqrt(6)/6": QBiQuad6_10(Fraction(0), Fraction(-1, 6), Fraction(0), Fraction(0)),
        "sqrt(6)/4": QBiQuad6_10(Fraction(0), Fraction(1, 4), Fraction(0), Fraction(0)),
        "-sqrt(6)/4": QBiQuad6_10(Fraction(0), Fraction(-1, 4), Fraction(0), Fraction(0)),
        "sqrt(6)/3": QBiQuad6_10(Fraction(0), Fraction(1, 3), Fraction(0), Fraction(0)),
        "-sqrt(6)/3": QBiQuad6_10(Fraction(0), Fraction(-1, 3), Fraction(0), Fraction(0)),
        "sqrt(15)/6": QBiQuad6_10(Fraction(0), Fraction(0), Fraction(0), Fraction(1, 6)),
        "-sqrt(15)/6": QBiQuad6_10(Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 6)),
    }
    if t not in table:
        raise ValueError(f"Unrecognized QLS(5, 25) exact entry: {s!r}")
    return table[t]


def verify_mcisqls16_exact_biquad() -> int:
    """Independently verify MCISQLS(16) in exact QBiQuad2_113 (scaled by 30*sqrt(113))."""
    z0 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    # Exact scaled parameters: entry * 30 * sqrt(113) in Z[sqrt(2), sqrt(113)]
    a1 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(0), Fraction(16))
    a2 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(-9), Fraction(4))
    a3 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(0), Fraction(9))
    a4 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(-9), Fraction(-4))
    b0 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(10), Fraction(0))
    b1 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(20), Fraction(0))
    d1 = QBiQuad2_113(Fraction(72), Fraction(31), Fraction(0), Fraction(0))
    d2 = QBiQuad2_113(Fraction(-72), Fraction(-144), Fraction(0), Fraction(0))
    d3 = QBiQuad2_113(Fraction(-63), Fraction(100), Fraction(0), Fraction(0))
    e1 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(0), Fraction(12))
    e2 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(12), Fraction(3))
    e3 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(12), Fraction(-3))
    h = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(15), Fraction(0))
    r2 = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(0), Fraction(15))
    diag_val = QBiQuad2_113(Fraction(0), Fraction(0), Fraction(30), Fraction(0))
    norm_sq = QBiQuad2_113(Fraction(101700), Fraction(0), Fraction(0), Fraction(0))

    orbits = [
        ((1, 3), (15, 2), 1, a1), ((1, 7), (15, 6), 1, a2), ((1, 11), (15, 10), 1, a3), ((1, 15), (15, 14), 1, a4),
        ((2, 1), (14, 15), 1, b1), ((2, 5), (14, 3), 1, b0), ((2, 9), (14, 7), 1, -b1),
        ((3, 7), (13, 4), 1, -h), ((3, 11), (13, 8), 1, -r2), ((3, 15), (13, 12), 1, -h),
        ((4, 2), (12, 14), 1, d1), ((4, 6), (12, 2), 1, d3), ((4, 10), (12, 6), 1, d2), ((4, 14), (12, 10), 1, -d3),
        ((5, 1), (11, 12), 1, -h), ((5, 9), (11, 4), 1, -h), ((5, 13), (11, 8), 1, r2),
        ((6, 3), (10, 13), 1, e1), ((6, 7), (10, 1), 1, e2), ((6, 11), (10, 5), 1, -e1), ((6, 15), (10, 9), 1, e3),
        ((7, 1), (9, 10), 1, a2), ((7, 5), (9, 14), 1, -a1), ((7, 9), (9, 2), 1, a4), ((7, 13), (9, 6), 1, -a3),
        ((8, 4), (8, 12), -1, -r2),
    ]
    M = [[z0 for _ in range(15)] for _ in range(15)]
    for (r1, c1), (r2_, c2), sgn, val in orbits:
        M[r1 - 1][c1 - 1] = val
        M[r2_ - 1][c2 - 1] = val if sgn == 1 else -val

    # 1. Zero diagonal
    for d in range(15):
        assert M[d][d] == z0
    # 2. Exact Z_16 involution symmetry with eps_8 = -1
    for d in range(1, 16):
        d2_idx = (16 - d) % 16
        sgn = -1 if d == d2_idx else 1
        for r in range(1, 16):
            if r == d:
                continue
            r2_idx = (r - d) % 16
            expected = M[d - 1][r - 1] if sgn == 1 else -M[d - 1][r - 1]
            assert M[d2_idx - 1][r2_idx - 1] == expected
    # 3. Exact scaled orthogonality M * M^T = 101700 * I_15
    for i in range(15):
        for j in range(15):
            ip = z0
            for k in range(15):
                ip = ip + M[i][k] * M[j][k]
            assert ip == (norm_sq if i == j else z0)
    # 4. Dynamic exact projective distinctness of all 136 upper-triangular cells
    rays = set()
    for i in range(16):
        for j in range(i, 16):
            if i == j:
                v = [diag_val if k == i else z0 for k in range(16)]
            else:
                d = (j - i) % 16
                v = [z0 if (k - i) % 16 == 0 else M[d - 1][((k - i) % 16) - 1] for k in range(16)]
            rays.add(canon_sign_biquad(v))
    assert len(rays) == 136
    return len(rays)


def verify_wr_das_kumar_bridge_fraction() -> bool:
    """Pure Python Fraction verification of W_R in O(5, Q) used for QLS(11, 108)."""
    eps, phi = Fraction(5, 13), Fraction(12, 13)
    assert eps * eps + phi * phi == Fraction(1)
    W_R = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), eps, phi, Fraction(0)],
        [Fraction(0), Fraction(0), phi, -eps, Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    for i in range(5):
        for j in range(5):
            ip = sum(W_R[i][k] * W_R[j][k] for k in range(5))
            assert ip == (Fraction(1) if i == j else Fraction(0))
    # Verify W_R maps e_2 -> R = eps*e_2 + phi*e_3 (present in POA(6, 28))
    # and e_3 -> phi*e_2 - eps*e_3 = S (orthogonal to R, absent from POA(6, 28))
    R_img = [W_R[r][2] for r in range(5)]
    S_img = [W_R[r][3] for r in range(5)]
    assert R_img == [Fraction(0), Fraction(0), eps, phi, Fraction(0)]
    assert S_img == [Fraction(0), Fraction(0), phi, -eps, Fraction(0)]
    assert sum(R_img[k] * S_img[k] for k in range(5)) == Fraction(0)
    return True


def verify_exact_bundle_oracle() -> dict[str, Any]:
    ew = json.loads(EXACT_JSON.read_text(encoding="utf-8"))

    # 1. Björck Paley primes (autocorrelation + exact Z-signature cardinalities)
    bp = ew["bjorck_paley"]
    bjorck_cards: dict[str, int] = {}
    for p_check in [7, 11, 19, 23, 31, 43, 47]:
        assert paley_autocorrelation_check(p_check), f"Paley autocorr failed at p={p_check}"
    for key in ["p11_cyclic_venn", "p19_cyclic_venn", "p23_cyclic_venn", "p31_cyclic_venn", "p43_cyclic_venn", "p47_cyclic_venn"]:
        rec = bp[key]
        c = bjorck_exact_cardinality(rec["p"], rec["perm"], conj=rec["conj"])
        assert c == rec["p"] ** 2 - 1
        bjorck_cards[key] = c
    c7 = bjorck_exact_cardinality(7, bp["p7_card41"]["perm"], conj=True)
    assert c7 == 41
    bjorck_cards["p7_card41"] = c7

    # 2. Petrescu BH(7, 6) over Zeta6 -> QLS(7, 45)
    pet = ew["petrescu_qls7_45"]
    A_pet = pet["A"]
    perm_pet = pet["perm"]
    for c1 in range(7):
        for c2 in range(7):
            s = Zeta6(0, 0)
            for r in range(7):
                s = s + zeta6_pow(A_pet[r][c1]).conj() * zeta6_pow(A_pet[r][c2])
            assert s == (Zeta6(7, 0) if c1 == c2 else Zeta6(0, 0))
    pet_rays = set()
    for i in range(7):
        for j in range(7):
            vec = [(A_pet[r][i] - A_pet[perm_pet[r]][j]) % 6 for r in range(7)]
            v0 = vec[0]
            pet_rays.add(tuple((x - v0) % 6 for x in vec))
    pet_card = len(pet_rays)
    assert pet_card == 45

    # 3. Golden-Ratio POA(5) in Q(sqrt(5)): BOTH exact orthogonality AND dynamic 20/20 ray count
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
    poa5_rays = {canon_sign_zsqrt(P5[i][j]) for i in range(5) for j in range(5) if i != j}
    poa5_card = len(poa5_rays)
    assert poa5_card == 20

    # 4. Sparse QLS(5, 25) over Q(sqrt(6), sqrt(10)): BOTH exact orthogonality AND dynamic 25/25 rays
    q5_raw = ew["order5_blocks"]["qls5_25_str"]
    Q5 = [[list(parse_qls5_25_entry(x) for x in q5_raw[i][j]) for j in range(5)] for i in range(5)]
    zb0 = QBiQuad6_10(Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    zb1 = QBiQuad6_10(Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    for i in range(5):
        for j1 in range(5):
            for j2 in range(5):
                ip = zb0
                for k in range(5):
                    ip = ip + Q5[i][j1][k] * Q5[i][j2][k]
                assert ip == (zb1 if j1 == j2 else zb0)
    for j in range(5):
        for i1 in range(5):
            for i2 in range(5):
                ip = zb0
                for k in range(5):
                    ip = ip + Q5[i1][j][k] * Q5[i2][j][k]
                assert ip == (zb1 if i1 == i2 else zb0)
    qls5_rays = {canon_sign_biquad6_10(Q5[i][j]) for i in range(5) for j in range(5)}
    qls5_card = len(qls5_rays)
    assert qls5_card == 25

    # 5. ALL NINE MCISQLS(n) witnesses (dynamic diag, sym, ortho, AND dynamic ray count!)
    mc = ew["mcisqls"]
    mc_cards: dict[str, int] = {}

    def check_zn_mat(name: str, p: int, M: list[list[Fraction]]) -> int:
        m = p - 1
        for d in range(m):
            assert M[d][d] == 0, f"{name} diag fail"
        for d in range(1, p):
            d2 = (p - d) % p
            for r in range(1, p):
                if r == d:
                    continue
                r2 = (r - d) % p
                assert M[d2 - 1][r2 - 1] == M[d - 1][r - 1], f"{name} sym fail"
        for i in range(m):
            for j in range(m):
                ip = sum(M[i][k] * M[j][k] for k in range(m))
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
        return check_zn_mat(name, p, M)

    mc_cards["n7_halfZ"] = check_int_mc("n7_halfZ", 7, 2, mc["n7_halfZ"]["f_num_div2"], True)
    M7_q = [[Fraction(x, 4) for x in row] for row in mc["n7_rat_family_t3"]["int_scaled_4"]]
    mc_cards["n7_rat_family_t3"] = check_zn_mat("n7_rat_family_t3", 7, M7_q)
    mc_cards["n11_thirdZ"] = check_int_mc("n11_thirdZ", 11, 3, mc["n11_thirdZ"]["f_num_div3"], True)
    mc_cards["n11_rat_family"] = check_int_mc("n11_rat_family", 11, 5, mc["n11_rat_family"]["f_num_div5"], True)
    mc_cards["n17_div17Z"] = check_int_mc("n17_div17Z", 17, 17, mc["n17_div17Z"]["f_num_div17"], False)
    mc_cards["n19_div19Z"] = check_int_mc("n19_div19Z", 19, 19, mc["n19_div19Z"]["f_num_div19"], False)

    # n=8 over Q(sqrt(2)) — dynamically verifies diag, eps_4=-1 sym, ortho, AND 36/36 rays!
    M8_raw = mc["n8_zsqrt2"]["zsqrt2_div2"]
    M8 = [[QSqrt(Fraction(a, 2), Fraction(b, 2), 2) for (a, b) in row] for row in M8_raw]
    z2, o2 = QSqrt(Fraction(0), Fraction(0), 2), QSqrt(Fraction(1), Fraction(0), 2)
    for d in range(7):
        assert M8[d][d] == z2
    for d in range(1, 8):
        d2_idx = (8 - d) % 8
        sgn = -1 if d == d2_idx else 1
        for r in range(1, 8):
            if r == d:
                continue
            r2_idx = (r - d) % 8
            exp8 = M8[d - 1][r - 1] if sgn == 1 else -M8[d - 1][r - 1]
            assert M8[d2_idx - 1][r2_idx - 1] == exp8
    for i in range(7):
        for j in range(7):
            ip = z2
            for k in range(7):
                ip = ip + M8[i][k] * M8[j][k]
            assert ip == (o2 if i == j else z2)
    rays8 = set()
    for i in range(8):
        for j in range(i, 8):
            if i == j:
                v = [o2 if k == i else z2 for k in range(8)]
            else:
                d = (j - i) % 8
                v = [z2 if (k - i) % 8 == 0 else M8[d - 1][((k - i) % 8) - 1] for k in range(8)]
            rays8.add(canon_sign_zsqrt(v))
    assert len(rays8) == 36
    mc_cards["n8_zsqrt2"] = len(rays8)

    # n=9 over Q(sqrt(5)) on F_3^2 — dynamically verifies diag, F_3^2 sym, ortho, AND 45/45 rays!
    def f32_add(a: int, b: int) -> int:
        return (((a // 3) + (b // 3)) % 3) * 3 + (((a % 3) + (b % 3)) % 3)

    def f32_neg(a: int) -> int:
        return ((-(a // 3)) % 3) * 3 + ((-(a % 3)) % 3)

    M9_raw = mc["n9_f32_golden"]["zsqrt5_div6"]
    M9 = [[QSqrt(Fraction(a, 6), Fraction(b, 6), 5) for (a, b) in row] for row in M9_raw]
    for d in range(8):
        assert M9[d][d] == z5
    for d in range(1, 9):
        d2_idx = f32_neg(d)
        for r in range(1, 9):
            if r == d:
                continue
            r2_idx = f32_add(r, f32_neg(d))
            assert M9[d2_idx - 1][r2_idx - 1] == M9[d - 1][r - 1]
    for i in range(8):
        for j in range(8):
            ip = z5
            for k in range(8):
                ip = ip + M9[i][k] * M9[j][k]
            assert ip == (o5 if i == j else z5)
    rays9 = set()
    for i in range(9):
        for j in range(i, 9):
            if i == j:
                v = [o5 if k == i else z5 for k in range(9)]
            else:
                d = f32_add(j, f32_neg(i))
                v = [z5 if f32_add(k, f32_neg(i)) == 0 else M9[d - 1][f32_add(k, f32_neg(i)) - 1] for k in range(9)]
            rays9.add(canon_sign_zsqrt(v))
    assert len(rays9) == 45
    mc_cards["n9_f32_golden"] = len(rays9)

    # n=16 over Q(sqrt(2), sqrt(113)) — dynamically verifies diag, eps_8=-1 sym, ortho, AND 136/136 rays!
    mc_cards["n16_q_sqrt2_sqrt113"] = verify_mcisqls16_exact_biquad()

    # n=13 over Q[theta]/(theta^3 - 11*theta^2 + 31*theta - 13) — dynamic diag, sym, ortho, AND 91/91 rays!
    f13_raw = mc["n13_cubic"]["f_cubic_scaled52"]
    f13 = [QCubic13(Fraction(c0, 52), Fraction(c1, 52), Fraction(c2, 52)) for (c0, c1, c2) in f13_raw]
    zc13 = QCubic13(Fraction(0), Fraction(0), Fraction(0))
    oc13 = QCubic13(Fraction(1), Fraction(0), Fraction(0))
    inv13 = [0] + [pow(d, -1, 13) for d in range(1, 13)]
    M13 = [[f13[(r * inv13[d]) % 13] for r in range(1, 13)] for d in range(1, 13)]
    for d in range(12):
        assert M13[d][d] == zc13
    for d in range(1, 13):
        d2_idx = (13 - d) % 13
        for r in range(1, 13):
            if r == d:
                continue
            r2_idx = (r - d) % 13
            assert M13[d2_idx - 1][r2_idx - 1] == M13[d - 1][r - 1]
    for i in range(12):
        for j in range(12):
            ip = zc13
            for k in range(12):
                ip = ip + M13[i][k] * M13[j][k]
            assert ip == (oc13 if i == j else zc13)
    rays13 = set()
    for i in range(13):
        for j in range(i, 13):
            if i == j:
                v = [oc13 if k == i else zc13 for k in range(13)]
            else:
                d = (j - i) % 13
                v = [zc13 if (k - i) % 13 == 0 else M13[d - 1][((k - i) % 13) - 1] for k in range(13)]
            rays13.add(canon_sign_cubic13(v))
    assert len(rays13) == 91
    mc_cards["n13_cubic"] = len(rays13)

    # n=23 over (1/23)Z[sqrt(2)] — dynamic diag, sym, ortho, AND 276/276 rays!
    f23_raw = mc["n23_zsqrt2"]["f_zsqrt2_scaled23"]
    f23 = [QSqrt(Fraction(a, 23), Fraction(b, 23), 2) for (a, b) in f23_raw]
    inv23 = [0] + [pow(d, -1, 23) for d in range(1, 23)]
    M23 = [[f23[(r * inv23[d]) % 23] for r in range(1, 23)] for d in range(1, 23)]
    for d in range(22):
        assert M23[d][d] == z2
    for d in range(1, 23):
        d2_idx = (23 - d) % 23
        for r in range(1, 23):
            if r == d:
                continue
            r2_idx = (r - d) % 23
            assert M23[d2_idx - 1][r2_idx - 1] == M23[d - 1][r - 1]
    for i in range(22):
        for j in range(22):
            ip = z2
            for k in range(22):
                ip = ip + M23[i][k] * M23[j][k]
            assert ip == (o2 if i == j else z2)
    rays23 = set()
    for i in range(23):
        for j in range(i, 23):
            if i == j:
                v = [o2 if k == i else z2 for k in range(23)]
            else:
                d = (j - i) % 23
                v = [z2 if (k - i) % 23 == 0 else M23[d - 1][((k - i) % 23) - 1] for k in range(23)]
            rays23.add(canon_sign_zsqrt(v))
    assert len(rays23) == 276
    mc_cards["n23_zsqrt2"] = len(rays23)

    # 6. Exact rational bridge W_R in O(5, Q) for QLS(11, 108)
    wr_ok = verify_wr_das_kumar_bridge_fraction()

    return {
        "engine": "python-stdlib-fraction-oracle",
        "bjorck": bjorck_cards,
        "petrescu_p7_card": pet_card,
        "poa5_card": poa5_card,
        "qls5_25_card": qls5_card,
        "mcisqls": mc_cards,
        "wr_das_kumar_bridge": wr_ok,
        "all_passed": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify_exact_bundle_oracle(), indent=2))
