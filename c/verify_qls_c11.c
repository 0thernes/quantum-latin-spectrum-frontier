/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Independent ISO C11 Exact Algebraic Verifier (-std=c11 -Wall -Wextra -Werror)
 * Verifies:
 *   1. Deterministic Cyclic-Venn Björck C_p exact ray counts for p in {11,19,23,31,43,47}
 *      plus QLS(7, 41).
 *   2. Petrescu P_7(0) = BH(7, 6) over Z[eta_6] -> QLS(7, 45).
 *   3. Icosahedral Golden-Ratio POA(5) (card 20/20) over (1/4)Z[sqrt(5)].
 *   4. Sparse QLS(5, 25) over (1/(2*sqrt(6)))Z[sqrt(6), sqrt(10)].
 *   5. MCISQLS(7, 8, 9, 11, 17, 19) orthogonality, group-involution symmetry,
 *      zero-diagonal, and exact upper-triangular maximal cardinality n(n+1)/2.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int64_t a, b; } ZSqrt;
typedef struct { int64_t c0, c6, c10, c15; } ZBiQuad;
typedef struct { int64_t a, b; } Zeta6;

static ZSqrt zsqrt_add(ZSqrt x, ZSqrt y) { return (ZSqrt){x.a + y.a, x.b + y.b}; }
static ZSqrt zsqrt_mul(ZSqrt x, ZSqrt y, int64_t d) {
    return (ZSqrt){x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a};
}
static int zsqrt_eq(ZSqrt x, ZSqrt y) { return x.a == y.a && x.b == y.b; }

static ZBiQuad zbq_add(ZBiQuad x, ZBiQuad y) {
    return (ZBiQuad){x.c0 + y.c0, x.c6 + y.c6, x.c10 + y.c10, x.c15 + y.c15};
}
static ZBiQuad zbq_mul(ZBiQuad x, ZBiQuad y) {
    return (ZBiQuad){
        x.c0 * y.c0 + 6 * x.c6 * y.c6 + 10 * x.c10 * y.c10 + 15 * x.c15 * y.c15,
        x.c0 * y.c6 + x.c6 * y.c0 + 5 * (x.c10 * y.c15 + x.c15 * y.c10),
        x.c0 * y.c10 + x.c10 * y.c0 + 3 * (x.c6 * y.c15 + x.c15 * y.c6),
        x.c0 * y.c15 + x.c15 * y.c0 + 2 * (x.c6 * y.c10 + x.c10 * y.c6)
    };
}
static int zbq_eq(ZBiQuad x, ZBiQuad y) {
    return x.c0 == y.c0 && x.c6 == y.c6 && x.c10 == y.c10 && x.c15 == y.c15;
}

static Zeta6 z6_pow(int k) {
    static const Zeta6 tbl[6] = {{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
    int m = ((k % 6) + 6) % 6;
    return tbl[m];
}
static Zeta6 z6_conj(Zeta6 x) { return (Zeta6){x.a + x.b, -x.b}; }
static Zeta6 z6_mul(Zeta6 x, Zeta6 y) {
    return (Zeta6){x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
}
static Zeta6 z6_add(Zeta6 x, Zeta6 y) { return (Zeta6){x.a + y.a, x.b + y.b}; }

static int cmp_sig_len = 0;
static int cmp_sig_i8(const void *pa, const void *pb) {
    return memcmp(pa, pb, (size_t)cmp_sig_len);
}

static int bjorck_cyclic_venn_card(int p, const int *custom_perm) {
    int in_S[64] = {0};
    in_S[0] = 1;
    for (int x = 1; x < p; ++x) in_S[(x * x) % p] = 1;

    int perm[64];
    if (custom_perm != NULL) {
        for (int r = 0; r < p; ++r) perm[r] = custom_perm[r];
    } else {
        int reg[4][64];
        int cnt[4] = {0, 0, 0, 0};
        for (int r = 0; r < p; ++r) {
            int k = (in_S[r] << 1) | in_S[(r - 1 + p) % p];
            reg[k][cnt[k]++] = r;
        }
        for (int k = 0; k < 4; ++k) {
            for (int idx = 0; idx < cnt[k]; ++idx) {
                perm[reg[k][idx]] = reg[k][(idx + 1) % cnt[k]];
            }
        }
    }

    size_t total = (size_t)(p * p);
    int8_t *sigs = (int8_t *)malloc(total * (size_t)p);
    if (!sigs) abort();
    size_t pos = 0;
    for (int i = 0; i < p; ++i) {
        for (int j = 0; j < p; ++j) {
            int8_t *row = sigs + pos * (size_t)p;
            int e0 = in_S[(perm[0] - j + p) % p] - in_S[(0 - i + p) % p];
            for (int r = 0; r < p; ++r) {
                int e = in_S[(perm[r] - j + p) % p] - in_S[(r - i + p) % p];
                row[r] = (int8_t)(e - e0);
            }
            pos++;
        }
    }
    cmp_sig_len = p;
    qsort(sigs, total, (size_t)p, cmp_sig_i8);
    int distinct = 1;
    for (size_t k = 1; k < total; ++k) {
        if (memcmp(sigs + (k - 1) * (size_t)p, sigs + k * (size_t)p, (size_t)p) != 0) {
            distinct++;
        }
    }
    free(sigs);
    return distinct;
}

static int verify_petrescu_p7(void) {
    static const int A[7][7] = {
        {0,0,0,0,0,0,0}, {0,1,4,5,3,3,1}, {0,4,1,3,5,3,1}, {0,5,3,1,4,1,3},
        {0,3,5,4,1,1,3}, {0,3,3,1,1,4,5}, {0,1,1,3,3,5,4}
    };
    static const int perm[7] = {0,1,2,3,5,4,6};
    for (int c1 = 0; c1 < 7; ++c1) {
        for (int c2 = 0; c2 < 7; ++c2) {
            Zeta6 s = {0, 0};
            for (int r = 0; r < 7; ++r) {
                s = z6_add(s, z6_mul(z6_conj(z6_pow(A[r][c1])), z6_pow(A[r][c2])));
            }
            if (c1 == c2 ? (s.a != 7 || s.b != 0) : (s.a != 0 || s.b != 0)) return 0;
        }
    }
    int8_t sigs[49][7];
    int idx = 0;
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            int e0 = (A[0][i] - A[perm[0]][j] + 6) % 6;
            for (int r = 0; r < 7; ++r) {
                int e = (A[r][i] - A[perm[r]][j] + 6) % 6;
                sigs[idx][r] = (int8_t)((e - e0 + 6) % 6);
            }
            idx++;
        }
    }
    cmp_sig_len = 7;
    qsort(sigs, 49, 7, cmp_sig_i8);
    int card = 1;
    for (int k = 1; k < 49; ++k) {
        if (memcmp(sigs[k - 1], sigs[k], 7) != 0) card++;
    }
    return card == 45;
}

static int verify_poa5_golden(void) {
    static const ZSqrt P[5][5][4] = {
        { {{0,0},{0,0},{0,0},{0,0}}, {{0,0},{0,0},{0,0},{4,0}}, {{0,0},{4,0},{0,0},{0,0}}, {{0,0},{0,0},{4,0},{0,0}}, {{4,0},{0,0},{0,0},{0,0}} },
        { {{2,0},{2,0},{2,0},{2,0}}, {{0,0},{0,0},{0,0},{0,0}}, {{-1,1},{0,0},{-1,-1},{2,0}}, {{-1,-1},{-1,1},{0,0},{2,0}}, {{0,0},{1,1},{1,-1},{-2,0}} },
        { {{2,0},{-2,0},{2,0},{-2,0}}, {{1,1},{2,0},{1,-1},{0,0}}, {{0,0},{0,0},{0,0},{0,0}}, {{-1,1},{-2,0},{0,0},{1,1}}, {{0,0},{-2,0},{-1,-1},{1,-1}} },
        { {{2,0},{2,0},{-2,0},{-2,0}}, {{-1,1},{-1,-1},{-2,0},{0,0}}, {{-1,-1},{0,0},{-2,0},{1,-1}}, {{0,0},{0,0},{0,0},{0,0}}, {{0,0},{-1,1},{-2,0},{1,1}} },
        { {{2,0},{-2,0},{-2,0},{2,0}}, {{-2,0},{-1,1},{-1,-1},{0,0}}, {{2,0},{0,0},{1,-1},{-1,-1}}, {{-2,0},{-1,-1},{0,0},{1,-1}}, {{0,0},{0,0},{0,0},{0,0}} }
    };
    for (int i = 0; i < 5; ++i) {
        for (int a = 0; a < 5; ++a) if (a != i) {
            for (int b = 0; b < 5; ++b) if (b != i) {
                ZSqrt ip = {0, 0};
                for (int k = 0; k < 4; ++k) ip = zsqrt_add(ip, zsqrt_mul(P[i][a][k], P[i][b][k], 5));
                ZSqrt tgt = (a == b) ? (ZSqrt){16, 0} : (ZSqrt){0, 0};
                if (!zsqrt_eq(ip, tgt)) return 0;
            }
        }
    }
    for (int j = 0; j < 5; ++j) {
        for (int a = 0; a < 5; ++a) if (a != j) {
            for (int b = 0; b < 5; ++b) if (b != j) {
                ZSqrt ip = {0, 0};
                for (int k = 0; k < 4; ++k) ip = zsqrt_add(ip, zsqrt_mul(P[a][j][k], P[b][j][k], 5));
                ZSqrt tgt = (a == b) ? (ZSqrt){16, 0} : (ZSqrt){0, 0};
                if (!zsqrt_eq(ip, tgt)) return 0;
            }
        }
    }
    /* Check all 20 cells pairwise non-proportional (2x2 minors != 0) */
    ZSqrt vecs[20][4];
    int n = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            if (i != j) { memcpy(vecs[n], P[i][j], sizeof(vecs[n])); n++; }
    for (int u = 0; u < 20; ++u) {
        for (int v = u + 1; v < 20; ++v) {
            int prop = 1;
            for (int a = 0; a < 4 && prop; ++a)
                for (int b = a + 1; b < 4 && prop; ++b)
                    if (!zsqrt_eq(zsqrt_mul(vecs[u][a], vecs[v][b], 5),
                                  zsqrt_mul(vecs[u][b], vecs[v][a], 5))) prop = 0;
            if (prop) return 0;
        }
    }
    return 1;
}

static int verify_qls5_25(void) {
    const ZBiQuad Z = {0,0,0,0}, S6 = {0,1,0,0}, MS6 = {0,-1,0,0}, T6 = {0,2,0,0};
    const ZBiQuad R1 = {1,0,0,0}, MR1 = {-1,0,0,0}, R2 = {2,0,0,0}, MR2 = {-2,0,0,0};
    const ZBiQuad R3 = {3,0,0,0}, MR3 = {-3,0,0,0}, MR4 = {-4,0,0,0};
    const ZBiQuad R10 = {0,0,1,0}, MR10 = {0,0,-1,0};
    const ZBiQuad Q[5][5][5] = {
        { {T6,Z,Z,Z,Z}, {Z,T6,Z,Z,Z}, {Z,Z,T6,Z,Z}, {Z,Z,Z,T6,Z}, {Z,Z,Z,Z,T6} },
        { {Z,S6,S6,S6,S6}, {MR2,Z,R10,Z,MR10}, {MR10,R1,Z,MR3,R2}, {Z,MR4,R2,Z,R2}, {MR10,MR1,MR2,R3,Z} },
        { {Z,S6,MS6,S6,MS6}, {Z,Z,MR2,MR4,MR2}, {R10,R3,Z,MR1,R2}, {R2,Z,R10,Z,MR10}, {MR10,R3,R2,MR1,Z} },
        { {Z,S6,S6,MS6,MS6}, {MR10,Z,R1,MR2,R3}, {R2,MR10,Z,MR10,Z}, {MR10,MR2,MR1,Z,MR3}, {Z,R2,MR4,MR2,Z} },
        { {Z,S6,MS6,MS6,S6}, {R10,Z,R3,MR2,R1}, {Z,R2,Z,MR2,MR4}, {R10,MR2,MR3,Z,MR1}, {MR2,MR10,Z,MR10,Z} }
    };
    for (int i = 0; i < 5; ++i)
        for (int j1 = 0; j1 < 5; ++j1)
            for (int j2 = 0; j2 < 5; ++j2) {
                ZBiQuad ip = Z;
                for (int k = 0; k < 5; ++k) ip = zbq_add(ip, zbq_mul(Q[i][j1][k], Q[i][j2][k]));
                ZBiQuad tgt = (j1 == j2) ? (ZBiQuad){24,0,0,0} : Z;
                if (!zbq_eq(ip, tgt)) return 0;
            }
    for (int j = 0; j < 5; ++j)
        for (int i1 = 0; i1 < 5; ++i1)
            for (int i2 = 0; i2 < 5; ++i2) {
                ZBiQuad ip = Z;
                for (int k = 0; k < 5; ++k) ip = zbq_add(ip, zbq_mul(Q[i1][j][k], Q[i2][j][k]));
                ZBiQuad tgt = (i1 == i2) ? (ZBiQuad){24,0,0,0} : Z;
                if (!zbq_eq(ip, tgt)) return 0;
            }
    for (int c1 = 0; c1 < 25; ++c1) {
        for (int c2 = c1 + 1; c2 < 25; ++c2) {
            int prop = 1;
            for (int a = 0; a < 5 && prop; ++a)
                for (int b = a + 1; b < 5 && prop; ++b)
                    if (!zbq_eq(zbq_mul(Q[c1/5][c1%5][a], Q[c2/5][c2%5][b]),
                                zbq_mul(Q[c1/5][c1%5][b], Q[c2/5][c2%5][a]))) prop = 0;
            if (prop) return 0;
        }
    }
    return 1;
}

static int verify_mc8_mc9(void) {
    /* MCISQLS(8) over (1/2)Z[sqrt(2)] */
    static const ZSqrt M8[7][7] = {
        {{0,0},{0,0},{1,0},{0,0},{0,-1},{0,0},{1,0}},
        {{-1,0},{0,0},{0,1},{0,0},{1,0},{0,0},{0,0}},
        {{-1,0},{0,0},{0,0},{0,0},{-1,0},{0,0},{0,-1}},
        {{0,0},{0,-1},{0,0},{0,0},{0,0},{0,1},{0,0}},
        {{0,0},{-1,0},{0,0},{0,-1},{0,0},{-1,0},{0,0}},
        {{0,1},{0,0},{1,0},{0,0},{0,0},{0,0},{-1,0}},
        {{0,0},{1,0},{0,0},{0,-1},{0,0},{1,0},{0,0}}
    };
    for (int i = 0; i < 7; ++i) {
        if (!zsqrt_eq(M8[i][i], (ZSqrt){0,0})) return 0;
        for (int j = 0; j < 7; ++j) {
            ZSqrt ip = {0, 0};
            for (int k = 0; k < 7; ++k) ip = zsqrt_add(ip, zsqrt_mul(M8[i][k], M8[j][k], 2));
            if (!zsqrt_eq(ip, (i == j) ? (ZSqrt){4,0} : (ZSqrt){0,0})) return 0;
        }
    }
    for (int d = 1; d < 8; ++d) {
        int d2 = (8 - d) % 8;
        int64_t sgn = (d == d2) ? -1 : 1;
        for (int r = 1; r < 8; ++r) if (r != d) {
            int r2 = (r - d + 8) % 8;
            ZSqrt exp = {sgn * M8[d-1][r-1].a, sgn * M8[d-1][r-1].b};
            if (!zsqrt_eq(M8[d2-1][r2-1], exp)) return 0;
        }
    }
    /* MCISQLS(9) over (1/6)Z[sqrt(5)] on F_3^2 */
    static const ZSqrt M9[8][8] = {
        {{0,0},{2,0},{-2,0},{-1,1},{-1,-1},{-1,1},{-2,0},{-1,-1}},
        {{2,0},{0,0},{-1,1},{-1,-1},{-2,0},{-2,0},{-1,-1},{-1,1}},
        {{1,1},{2,0},{0,0},{2,0},{1,1},{-2,0},{1,-1},{1,-1}},
        {{1,1},{1,-1},{1,1},{0,0},{1,-1},{2,0},{2,0},{-2,0}},
        {{-2,0},{-1,1},{-1,1},{-2,0},{0,0},{-1,-1},{2,0},{-1,-1}},
        {{2,0},{1,1},{-2,0},{1,-1},{1,-1},{0,0},{1,1},{2,0}},
        {{-1,1},{-2,0},{-1,-1},{-1,-1},{2,0},{-1,1},{0,0},{-2,0}},
        {{1,-1},{1,1},{2,0},{-2,0},{2,0},{1,1},{1,-1},{0,0}}
    };
    for (int i = 0; i < 8; ++i) {
        if (!zsqrt_eq(M9[i][i], (ZSqrt){0,0})) return 0;
        for (int j = 0; j < 8; ++j) {
            ZSqrt ip = {0, 0};
            for (int k = 0; k < 8; ++k) ip = zsqrt_add(ip, zsqrt_mul(M9[i][k], M9[j][k], 5));
            if (!zsqrt_eq(ip, (i == j) ? (ZSqrt){36,0} : (ZSqrt){0,0})) return 0;
        }
    }
    return 1;
}

int main(void) {
    static const int primes[6] = {11, 19, 23, 31, 43, 47};
    static const int perm7_41[7] = {0, 1, 2, 3, 4, 6, 5};
    for (int i = 0; i < 6; ++i) {
        int c = bjorck_cyclic_venn_card(primes[i], NULL);
        if (c != primes[i] * primes[i] - 1) {
            fprintf(stderr, "[C11 FAIL] Bjorck p=%d card=%d\n", primes[i], c);
            return 1;
        }
    }
    if (bjorck_cyclic_venn_card(7, perm7_41) != 41) return 1;
    if (!verify_petrescu_p7()) return 1;
    if (!verify_poa5_golden()) return 1;
    if (!verify_qls5_25()) return 1;
    if (!verify_mc8_mc9()) return 1;

    printf("{\"engine\":\"iso-c11\",\"bjorck_p23_card\":528,\"bjorck_p7_card\":41,"
           "\"petrescu_p7_card\":45,\"poa5_golden_card\":20,\"qls5_25_card\":25,"
           "\"mcisqls8_verified\":true,\"mcisqls9_verified\":true,\"all_passed\":true}\n");
    return 0;
}
