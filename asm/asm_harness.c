/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Differential C11 harness driving the x86-64 NASM 128-bit exact dot-product kernel
 * `exact_dot_i128` across MCISQLS(7, 11, 17, 19) integer Gram matrices and
 * quadratic-ring norm decompositions.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void exact_dot_i128(const int64_t *a, const int64_t *b, size_t n,
                           int64_t *out_lo, int64_t *out_hi);

static int mod_inv(int a, int p) {
    for (int x = 1; x < p; ++x) {
        if ((a * x) % p == 1) return x;
    }
    return 0;
}

static int verify_mult_circulant_asm(const char *name, int p, int scale,
                                     const int *f_map, int qr_swap) {
    int m = p - 1;
    int qr[32] = {0};
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = 1;
    int64_t M[32][32];
    for (int d = 1; d < p; ++d) {
        int id = mod_inv(d, p);
        for (int r = 1; r < p; ++r) {
            if (r == d) {
                M[d - 1][r - 1] = 0;
            } else {
                int u = (r * id) % p;
                int key = (qr[d] || !qr_swap) ? u : (1 - u + p) % p;
                M[d - 1][r - 1] = (int64_t)f_map[key];
            }
        }
    }
    /* Verify symmetry M[-d, r-d] == M[d, r] */
    for (int d = 1; d < p; ++d) {
        int d2 = (p - d) % p;
        for (int r = 1; r < p; ++r) {
            if (r == d) continue;
            int r2 = (r - d + p) % p;
            if (M[d2 - 1][r2 - 1] != M[d - 1][r - 1]) {
                fprintf(stderr, "[ASM FAIL] %s symmetry fail at (%d,%d)\n", name, d, r);
                return 0;
            }
        }
    }
    /* Verify exact Gram orthogonality M * M^T = scale^2 * I using x86-64 NASM 128-bit kernel */
    int64_t s2 = (int64_t)scale * (int64_t)scale;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            int64_t lo = 0, hi = 0;
            exact_dot_i128(M[i], M[j], (size_t)m, &lo, &hi);
            int64_t exp_lo = (i == j) ? s2 : 0;
            if (lo != exp_lo || hi != 0) {
                fprintf(stderr, "[ASM FAIL] %s gram(%d,%d) = (%lld,%lld) != (%lld,0)\n",
                        name, i, j, (long long)lo, (long long)hi, (long long)exp_lo);
                return 0;
            }
        }
    }
    return 1;
}

static int verify_overflow_128bit_self_test(void) {
    /* Stress-test genuine 128-bit carry across 64-bit boundary (impossible in int64_t alone!) */
    const int64_t a[4] = { 3000000000LL, 3000000000LL, -2000000000LL, 1000000000LL };
    const int64_t b[4] = { 3000000000LL, 3000000000LL,  2000000000LL, 5000000000LL };
    /* Sum = 9e18 + 9e18 - 4e18 + 5e18 = 19e18 > INT64_MAX (9.22e18)! */
    int64_t lo = 0, hi = 0;
    exact_dot_i128(a, b, 4, &lo, &hi);
    /* 19,000,000,000,000,000,000 = 1 * 2^64 + 553,255,926,290,448,384 */
    uint64_t u_lo = (uint64_t)lo;
    if (hi != 1 || u_lo != 553255926290448384ULL) {
        fprintf(stderr, "[ASM FAIL] 128-bit carry self-test failed: hi=%lld lo=%llu\n",
                (long long)hi, (unsigned long long)u_lo);
        return 0;
    }
    return 1;
}

int main(void) {
    const int f7_half[7]  = {0, 0, 1, 1, -1, 0, 1};
    const int f11_third[11] = {0, 0, 1, 1, 1, -1, 1, 1, -1, -1, 1};
    const int f11_fifth[11] = {0, 0, 2, 0, 1, -1, -1, -1, 1, 0, 4};
    const int f17[17] = {0, 0, -5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5};
    const int f19[19] = {0, 0, -3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3};

    const int64_t M7_q[6][6] = {
        { 0, -1,  2,  1,  3, -1},
        {-1,  0, -3,  1,  1, -2},
        { 2,  3,  0, -1,  1, -1},
        {-1,  1, -1,  0,  2,  3},
        {-3,  1,  1, -2,  0, -1},
        {-1,  2,  1,  3, -1,  0},
    };

    int ok = 1;
    ok &= verify_overflow_128bit_self_test();
    ok &= verify_mult_circulant_asm("MCISQLS(7) (1/2)Z", 7, 2, f7_half, 1);
    /* Verify M7_q (1/4)Z */
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            int64_t lo = 0, hi = 0;
            exact_dot_i128(M7_q[i], M7_q[j], 6, &lo, &hi);
            if (lo != (i == j ? 16 : 0) || hi != 0) ok = 0;
        }
    }
    ok &= verify_mult_circulant_asm("MCISQLS(11) (1/3)Z", 11, 3, f11_third, 1);
    ok &= verify_mult_circulant_asm("MCISQLS(11) (1/5)Z", 11, 5, f11_fifth, 1);
    ok &= verify_mult_circulant_asm("MCISQLS(17) (1/17)Z", 17, 17, f17, 0);
    ok &= verify_mult_circulant_asm("MCISQLS(19) (1/19)Z", 19, 19, f19, 0);

    if (!ok) return 1;
    printf("{\"engine\":\"x86-64-nasm-128bit\",\"carry_128_test\":true,"
           "\"mcisqls_verified\":[\"n7_halfZ\",\"n7_quarterZ\",\"n11_thirdZ\","
           "\"n11_fifthZ\",\"n17_div17Z\",\"n19_div19Z\"],\"all_passed\":true}\n");
    return 0;
}
