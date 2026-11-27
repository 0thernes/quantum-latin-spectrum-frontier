/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * CBMC Bounded Model Checking Harness for Exact Algebraic Ring & Invariant Kernels
 * (Build Standard v1.2.0 Item B25).
 *
 * Four modular bounded symbolic proofs (signed-overflow-free, bounds-checked, pointer-checked):
 *   1. cbmc_zsqrt_laws         : ZSqrt<d> (d in {2, 5}) commutativity & distributivity
 *   2. cbmc_zbiquad_laws       : ZBiQuad2_113 (MCISQLS(16) ring) commutativity & distributivity
 *   3. cbmc_mcisqls_curves     : MCISQLS(7)(p/q) & MCISQLS(11)(p/q) norm & orthogonality
 *   4. cbmc_bjorck_mod_invariant: Björck non-cyclotomic c_k = q_k*(m+1) + 1 != 0 (m in [1,12], k<=6)
 */
#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER__
int32_t nondet_i32(void);
#else
static int32_t nondet_i32(void) { return 3; }
#endif

typedef struct { int32_t a, b; } ZSqrt;
typedef struct { int32_t c0, c1, c2, c3; } ZBiQuad2_113;

static ZSqrt zsqrt_add(ZSqrt x, ZSqrt y) { return (ZSqrt){x.a + y.a, x.b + y.b}; }
static ZSqrt zsqrt_mul(ZSqrt x, ZSqrt y, int32_t d) {
    return (ZSqrt){x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a};
}
static int zsqrt_eq(ZSqrt x, ZSqrt y) { return x.a == y.a && x.b == y.b; }

static ZBiQuad2_113 zbq_add(ZBiQuad2_113 x, ZBiQuad2_113 y) {
    return (ZBiQuad2_113){x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3};
}
static ZBiQuad2_113 zbq_mul(ZBiQuad2_113 x, ZBiQuad2_113 y) {
    return (ZBiQuad2_113){
        x.c0 * y.c0 + 2 * x.c1 * y.c1 + 113 * x.c2 * y.c2 + 226 * x.c3 * y.c3,
        x.c0 * y.c1 + x.c1 * y.c0 + 113 * (x.c2 * y.c3 + x.c3 * y.c2),
        x.c0 * y.c2 + x.c2 * y.c0 + 2 * (x.c1 * y.c3 + x.c3 * y.c1),
        x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1
    };
}
static int zbq_eq(ZBiQuad2_113 x, ZBiQuad2_113 y) {
    return x.c0 == y.c0 && x.c1 == y.c1 && x.c2 == y.c2 && x.c3 == y.c3;
}

void cbmc_zsqrt_laws(void) {
    int32_t a1 = nondet_i32(), b1 = nondet_i32();
    int32_t a2 = nondet_i32(), b2 = nondet_i32();
    int32_t a3 = nondet_i32(), b3 = nondet_i32();
    int32_t d  = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(a1 >= -256 && a1 <= 256 && b1 >= -256 && b1 <= 256);
    __CPROVER_assume(a2 >= -256 && a2 <= 256 && b2 >= -256 && b2 <= 256);
    __CPROVER_assume(a3 >= -256 && a3 <= 256 && b3 >= -256 && b3 <= 256);
    __CPROVER_assume(d == 2 || d == 5);
#else
    d = 5;
#endif
    ZSqrt x = {a1, b1}, y = {a2, b2}, z = {a3, b3};
    assert(zsqrt_eq(zsqrt_mul(x, y, d), zsqrt_mul(y, x, d)));
    assert(zsqrt_eq(zsqrt_mul(x, zsqrt_add(y, z), d),
                    zsqrt_add(zsqrt_mul(x, y, d), zsqrt_mul(x, z, d))));
}

void cbmc_zbiquad_laws(void) {
    int32_t u0 = nondet_i32(), u1 = nondet_i32(), u2 = nondet_i32(), u3 = nondet_i32();
    int32_t v0 = nondet_i32(), v1 = nondet_i32(), v2 = nondet_i32(), v3 = nondet_i32();
    int32_t w0 = nondet_i32(), w1 = nondet_i32(), w2 = nondet_i32(), w3 = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(u0 >= -200 && u0 <= 200 && u1 >= -200 && u1 <= 200 && u2 >= -200 && u2 <= 200 && u3 >= -200 && u3 <= 200);
    __CPROVER_assume(v0 >= -200 && v0 <= 200 && v1 >= -200 && v1 <= 200 && v2 >= -200 && v2 <= 200 && v3 >= -200 && v3 <= 200);
    __CPROVER_assume(w0 >= -200 && w0 <= 200 && w1 >= -200 && w1 <= 200 && w2 >= -200 && w2 <= 200 && w3 >= -200 && w3 <= 200);
#endif
    ZBiQuad2_113 bx = {u0, u1, u2, u3};
    ZBiQuad2_113 by = {v0, v1, v2, v3};
    ZBiQuad2_113 bz = {w0, w1, w2, w3};
    assert(zbq_eq(zbq_mul(bx, by), zbq_mul(by, bx)));
    assert(zbq_eq(zbq_mul(bx, zbq_add(by, bz)), zbq_add(zbq_mul(bx, by), zbq_mul(bx, bz))));
}

void cbmc_mcisqls_curves(void) {
    int32_t P = nondet_i32(), Q = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(P >= -32 && P <= 32 && Q >= -32 && Q <= 32);
#endif
    int32_t D7 = P * P + 7 * Q * Q;
    int32_t a7 = 2 * Q * (P - Q);
    int32_t b7 = 2 * Q * (P + 3 * Q);
    int32_t c7 = P * P - Q * Q;
    assert(3 * a7 * a7 + b7 * b7 + c7 * c7 == D7 * D7);
    assert(b7 * c7 - a7 * (b7 + c7) - a7 * a7 == 0);

    int32_t D11 = P * P + 11 * Q * Q;
    int32_t c11 = 2 * Q * (P + Q);
    int32_t a11 = 2 * Q * (5 * Q - P);
    int32_t b11 = P * P - Q * Q;
    assert(5 * c11 * c11 + a11 * a11 + b11 * b11 == D11 * D11);
    assert(a11 * b11 + c11 * (a11 + b11) - 2 * c11 * c11 == 0);
}

void cbmc_bjorck_mod_invariant(void) {
    /* Verify c_k = q_k * (m + 1) + 1 (hence c_k == 1 mod (m + 1) and c_k != 0)
     * inductively for all m in [1, 12], k in [1, 6] without symbolic division or overflow. */
    int32_t m_in = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(m_in >= 1 && m_in <= 12);
#else
    m_in = 5;
#endif
    int64_t m = m_in;
    int64_t mod = m + 1;
    int64_t ck = 1, dk = 0, qk = 0;
    for (int k = 1; k <= 6; ++k) {
        assert(ck == qk * mod + 1);
        assert(ck != 0);
        int64_t nc = -(2 * m + 1) * ck + mod * dk;
        int64_t nd = -mod * ck;
        int64_t nq = -(2 * m + 1) * qk - 2 + dk;
        ck = nc;
        dk = nd;
        qk = nq;
    }
}

int main(void) {
    cbmc_zsqrt_laws();
    cbmc_zbiquad_laws();
    cbmc_mcisqls_curves();
    cbmc_bjorck_mod_invariant();
    return 0;
}
