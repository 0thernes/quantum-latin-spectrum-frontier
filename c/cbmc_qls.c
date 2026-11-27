/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * CBMC Bounded Model Checking Harness for Exact C11 Algebraic Kernels (Build Standard B25).
 *
 * Complements Lean 4.35.0's unbounded algebraic proofs by formally proving C11 machine-level
 * safety under --signed-overflow-check --bounds-check --pointer-check across all bounded inputs:
 *   1. cbmc_zsqrt_safety        : ZSqrt<d> (d in {2, 5}) zero signed-overflow & zero-identity
 *   2. cbmc_zbiquad_safety      : ZBiQuad2_113 (MCISQLS(16) ring) zero signed-overflow & dot16 bounds
 *   3. cbmc_mcisqls_curve_safety: MCISQLS(7)(P/Q) & MCISQLS(11)(P/Q) zero overflow & D > 0 for (P,Q)!=(0,0)
 *   4. cbmc_bjorck_and_dot_safe : Björck recurrence zero overflow (m in [1,12], k<=6) & array dot bounds
 */
#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER__
int32_t nondet_i32(void);
#else
static int32_t nondet_i32(void) { return 3; }
#endif

typedef struct { int64_t a, b; } ZSqrt;
typedef struct { int64_t c0, c1, c2, c3; } ZBiQuad2_113;

static ZSqrt zsqrt_add(ZSqrt x, ZSqrt y) { return (ZSqrt){x.a + y.a, x.b + y.b}; }
static ZSqrt zsqrt_mul(ZSqrt x, ZSqrt y, int64_t d) {
    return (ZSqrt){x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a};
}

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

void cbmc_zsqrt_safety(void) {
    int32_t a1 = nondet_i32(), b1 = nondet_i32();
    int32_t a2 = nondet_i32(), b2 = nondet_i32();
    int32_t d  = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(a1 >= -256 && a1 <= 256 && b1 >= -256 && b1 <= 256);
    __CPROVER_assume(a2 >= -256 && a2 <= 256 && b2 >= -256 && b2 <= 256);
    __CPROVER_assume(d == 2 || d == 5);
#else
    d = 5;
#endif
    ZSqrt x = {a1, b1}, y = {a2, b2}, one = {1, 0};
    ZSqrt prod = zsqrt_mul(x, y, d);
    ZSqrt sum = zsqrt_add(prod, zsqrt_mul(x, one, d));
    /* Zero signed overflow verified automatically by --signed-overflow-check; verify unit & bounds */
    assert(zsqrt_mul(x, one, d).a == x.a && zsqrt_mul(x, one, d).b == x.b);
    assert(sum.a >= -1000000 && sum.a <= 1000000);
    assert(sum.b >= -1000000 && sum.b <= 1000000);
}

void cbmc_zbiquad_safety(void) {
    /* Verify MCISQLS(16) ring Z[sqrt(2), sqrt(113)] over full witness bound [-200, 200]
     * (actual MCISQLS(16) scaled coefficients have max |c| = 144) plus 16-entry dot accumulation. */
    int32_t u0 = nondet_i32(), u1 = nondet_i32(), u2 = nondet_i32(), u3 = nondet_i32();
    int32_t v0 = nondet_i32(), v1 = nondet_i32(), v2 = nondet_i32(), v3 = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(u0 >= -200 && u0 <= 200 && u1 >= -200 && u1 <= 200 && u2 >= -200 && u2 <= 200 && u3 >= -200 && u3 <= 200);
    __CPROVER_assume(v0 >= -200 && v0 <= 200 && v1 >= -200 && v1 <= 200 && v2 >= -200 && v2 <= 200 && v3 >= -200 && v3 <= 200);
#endif
    ZBiQuad2_113 bx = {u0, u1, u2, u3};
    ZBiQuad2_113 by = {v0, v1, v2, v3};
    ZBiQuad2_113 one = {1, 0, 0, 0};
    ZBiQuad2_113 p = zbq_mul(bx, by);
    ZBiQuad2_113 acc = {0, 0, 0, 0};
    for (int k = 0; k < 16; ++k) {
        acc = zbq_add(acc, p);
    }
    assert(zbq_mul(bx, one).c0 == bx.c0 && zbq_mul(bx, one).c3 == bx.c3);
    /* Concrete MCISQLS(16) diagonal squared norm (30*sqrt(113))^2 == 101700 */
    ZBiQuad2_113 diag = {0, 0, 30, 0};
    ZBiQuad2_113 dsq = zbq_mul(diag, diag);
    assert(dsq.c0 == 101700 && dsq.c1 == 0 && dsq.c2 == 0 && dsq.c3 == 0);
    assert(acc.c0 >= -300000000LL && acc.c0 <= 300000000LL);
}

void cbmc_mcisqls_curve_safety(void) {
    /* Prove zero 64-bit signed overflow and strict positivity of denominators D7, D11
     * for ALL integer pairs (P, Q) in [-1024, 1024]^2 \ {(0,0)}. */
    int32_t p_in = nondet_i32(), q_in = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(p_in >= -1024 && p_in <= 1024 && q_in >= -1024 && q_in <= 1024);
    __CPROVER_assume(p_in != 0 || q_in != 0);
#endif
    int64_t P = p_in, Q = q_in;
    int64_t D7 = P * P + 7 * Q * Q;
    int64_t a7 = 2 * Q * (P - Q);
    int64_t b7 = 2 * Q * (P + 3 * Q);
    int64_t c7 = P * P - Q * Q;
    int64_t lhs7 = 3 * a7 * a7 + b7 * b7 + c7 * c7;
    int64_t rhs7 = D7 * D7;
    assert(D7 > 0);
    assert(lhs7 >= 0 && rhs7 > 0);

    int64_t D11 = P * P + 11 * Q * Q;
    int64_t c11 = 2 * Q * (P + Q);
    int64_t a11 = 2 * Q * (5 * Q - P);
    int64_t b11 = P * P - Q * Q;
    int64_t lhs11 = 5 * c11 * c11 + a11 * a11 + b11 * b11;
    int64_t rhs11 = D11 * D11;
    assert(D11 > 0);
    assert(lhs11 >= 0 && rhs11 > 0);

    /* Concrete sanity points t=3 (MCISQLS(7)) and t=2 (MCISQLS(11)) */
    int64_t a7_c = 4, b7_c = 12, c7_c = 8, D7_c = 16;
    assert(3 * a7_c * a7_c + b7_c * b7_c + c7_c * c7_c == D7_c * D7_c);
    assert(b7_c * c7_c - a7_c * (b7_c + c7_c) - a7_c * a7_c == 0);
}

void cbmc_bjorck_and_dot_safe(void) {
    /* 1. Björck recurrence signed-overflow freedom for m in [1, 12], k in [1, 6]. */
    int32_t m_in = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(m_in >= 1 && m_in <= 12);
#else
    m_in = 5;
#endif
    int64_t m = m_in;
    int64_t mod = m + 1;
    int64_t ck = 1, dk = 0;
    for (int k = 1; k <= 6; ++k) {
        int64_t nc = -(2 * m + 1) * ck + mod * dk;
        int64_t nd = -mod * ck;
        ck = nc;
        dk = nd;
    }
    /* Exact concrete check at m = 5 (Björck p = 23): c_k == 1 (mod 6) for k = 1..6 */
    int64_t c23 = 1, d23 = 0;
    for (int k = 1; k <= 6; ++k) {
        assert(((c23 % 6) + 6) % 6 == 1);
        assert(c23 != 0);
        int64_t nc = -11 * c23 + 6 * d23;
        int64_t nd = -6 * c23;
        c23 = nc;
        d23 = nd;
    }

    /* 2. Bounded array dot-product memory/pointer/bounds/overflow check for n in [0, 19]. */
    int64_t u[19], v[19];
    int32_t n = nondet_i32();
#ifdef __CPROVER__
    __CPROVER_assume(n >= 0 && n <= 19);
#else
    n = 19;
#endif
    int64_t dot = 0;
    for (int32_t i = 0; i < n; ++i) {
        int32_t ui = nondet_i32(), vi = nondet_i32();
#ifdef __CPROVER__
        __CPROVER_assume(ui >= -1000 && ui <= 1000 && vi >= -1000 && vi <= 1000);
#endif
        u[i] = ui;
        v[i] = vi;
        dot += u[i] * v[i];
    }
    assert(dot >= -19000000LL && dot <= 19000000LL);
}

int main(void) {
    cbmc_zsqrt_safety();
    cbmc_zbiquad_safety();
    cbmc_mcisqls_curve_safety();
    cbmc_bjorck_and_dot_safe();
    return 0;
}
