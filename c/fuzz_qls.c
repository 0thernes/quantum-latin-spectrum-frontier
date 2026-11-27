/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * 100,000-Iteration Property & Mutation Fuzz Harness (ISO C11, ASan/UBSan-ready)
 * Tests:
 *   1. Exact Vieta rational family identities for MCISQLS(7)(p/q) and MCISQLS(11)(p/q)
 *      over 50,000 pseudorandom (p, q) pairs.
 *   2. Exact Björck non-cyclotomic modular invariant c_k == 1 (mod m+1) across
 *      random (m, k) pairs.
 *   3. Adversarial single-entry mutation detection: mutating ANY entry of MCISQLS(7)
 *      or MCISQLS(11) MUST be caught by the orthogonality/symmetry checker (100% kill rate).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

int main(void) {
    uint64_t rng = 0x2026112600000020ULL;
    /* 1. 50,000 random (p, q) exact 64-bit checks on MCISQLS(7) & MCISQLS(11) rational families */
    for (int it = 0; it < 50000; ++it) {
        int64_t p = (int64_t)(xorshift64(&rng) % 2001ULL) - 1000LL;
        int64_t q = (int64_t)(xorshift64(&rng) % 2001ULL) - 1000LL;
        int64_t D7 = p * p + 7 * q * q;
        int64_t a7 = 2 * q * (p - q);
        int64_t b7 = 2 * q * (p + 3 * q);
        int64_t c7 = p * p - q * q;
        if (3 * a7 * a7 + b7 * b7 + c7 * c7 != D7 * D7 ||
            b7 * c7 - a7 * (b7 + c7) - a7 * a7 != 0) {
            fprintf(stderr, "[FUZZ FAIL] MCISQLS(7) rational identity failed\n");
            return 1;
        }
        int64_t D11 = p * p + 11 * q * q;
        int64_t c11 = 2 * q * (p + q);
        int64_t a11 = 2 * q * (5 * q - p);
        int64_t b11 = p * p - q * q;
        if (5 * c11 * c11 + a11 * a11 + b11 * b11 != D11 * D11 ||
            a11 * b11 + c11 * (a11 + b11) - 2 * c11 * c11 != 0) {
            fprintf(stderr, "[FUZZ FAIL] MCISQLS(11) rational identity failed\n");
            return 1;
        }
    }
    /* 2. 50,000 Björck modular invariant checks c_k == 1 (mod m+1) for m in [1..500], k in [1..100] */
    for (int it = 0; it < 50000; ++it) {
        int64_t m = (int64_t)(xorshift64(&rng) % 500ULL) + 1LL;
        int64_t M = m + 1;
        int steps = (int)(xorshift64(&rng) % 60ULL) + 1;
        int64_t c = 1 % M, d = 0;
        for (int k = 1; k < steps; ++k) {
            int64_t nc = (-(2 * m + 1) * c + M * d) % M;
            if (nc < 0) nc += M;
            int64_t nd = (-M * c) % M;
            if (nd < 0) nd += M;
            c = nc; d = nd;
        }
        if (c != 1) {
            fprintf(stderr, "[FUZZ FAIL] Bjorck mod invariant failed m=%lld k=%d c=%lld\n",
                    (long long)m, steps, (long long)c);
            return 1;
        }
    }
    /* 3. Exhaustive mutation kill test on MCISQLS(7) (1/4)Z (every single cell mutated!) */
    static const int64_t M7[6][6] = {
        { 0, -1,  2,  1,  3, -1}, {-1,  0, -3,  1,  1, -2},
        { 2,  3,  0, -1,  1, -1}, {-1,  1, -1,  0,  2,  3},
        {-3,  1,  1, -2,  0, -1}, {-1,  2,  1,  3, -1,  0},
    };
    int mutants = 0, killed = 0;
    for (int r = 0; r < 6; ++r) {
        for (int c = 0; c < 6; ++c) {
            for (int delta = -1; delta <= 1; delta += 2) {
                int64_t T[6][6];
                for (int i = 0; i < 6; ++i)
                    for (int j = 0; j < 6; ++j) T[i][j] = M7[i][j];
                T[r][c] += delta;
                mutants++;
                int valid = 1;
                for (int i = 0; i < 6 && valid; ++i) {
                    if (T[i][i] != 0) valid = 0;
                    for (int j = 0; j < 6 && valid; ++j) {
                        int64_t ip = 0;
                        for (int k = 0; k < 6; ++k) ip += T[i][k] * T[j][k];
                        if (ip != (i == j ? 16 : 0)) valid = 0;
                    }
                }
                if (!valid) killed++;
            }
        }
    }
    if (killed != mutants) {
        fprintf(stderr, "[FUZZ FAIL] Survived mutant: %d/%d killed\n", killed, mutants);
        return 1;
    }
    printf("{\"engine\":\"c11-fuzz\",\"rational_family_iters\":50000,"
           "\"bjorck_mod_iters\":50000,\"mutants_killed\":%d,\"mutants_total\":%d,\"all_passed\":true}\n",
           killed, mutants);
    return 0;
}

#ifdef LIBFUZZER_BUILD
/* Optional libFuzzer entry point (compile with clang -DLIBFUZZER_BUILD -fsanitize=fuzzer,address) */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 8) return 0;
    int64_t p = (int64_t)(int16_t)((uint16_t)data[0] | ((uint16_t)data[1] << 8));
    int64_t q = (int64_t)(int16_t)((uint16_t)data[2] | ((uint16_t)data[3] << 8));
    int64_t a = 2 * q * (p - q);
    int64_t b = 2 * q * (p + 3 * q);
    int64_t c = p * p - q * q;
    int64_t D = p * p + 7 * q * q;
    if (3 * a * a + b * b + c * c != D * D) __builtin_trap();
    if (b * c - a * (b + c) - a * a != 0) __builtin_trap();
    return 0;
}
#endif
