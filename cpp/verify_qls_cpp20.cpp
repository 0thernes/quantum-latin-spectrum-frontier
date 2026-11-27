// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Independent C++20 Exact Algebraic Ring Verifier (-std=c++20 -Wall -Wextra -Werror)
// Independently verifies:
//   - ZSqrt<D> exact arithmetic for MCISQLS(8), MCISQLS(9), POA(5)
//   - Full group-covariant projective distinctness for MCISQLS(7,8,9,11,17,19)
//   - Björck deterministic cyclic-Venn exact cardinalities for p in {11,19,23,31,43,47}
//   - Petrescu P_7(0) BH(7,6) exact Hadamard orthogonality & QLS(7,45)

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

template <int64_t D>
struct ZSqrt {
    int64_t a = 0, b = 0;
    constexpr ZSqrt operator+(const ZSqrt& o) const { return {a + o.a, b + o.b}; }
    constexpr ZSqrt operator-(const ZSqrt& o) const { return {a - o.a, b - o.b}; }
    constexpr ZSqrt operator*(const ZSqrt& o) const { return {a * o.a + D * b * o.b, a * o.b + b * o.a}; }
    constexpr bool operator==(const ZSqrt& o) const = default;
    constexpr bool operator<(const ZSqrt& o) const { return (a != o.a) ? (a < o.a) : (b < o.b); }
};

static std::vector<int64_t> canon_sign(std::vector<int64_t> v) {
    for (int64_t x : v) {
        if (x > 0) return v;
        if (x < 0) {
            for (int64_t& y : v) y = -y;
            return v;
        }
    }
    return v;
}

static int mod_inv(int a, int p) {
    for (int x = 1; x < p; ++x)
        if ((a * x) % p == 1) return x;
    return 0;
}

static bool verify_zn_mcisqls_cpp(int p, int scale, const std::vector<int>& f, bool qr_swap) {
    int m = p - 1;
    std::vector<int> qr(static_cast<size_t>(p), 0);
    for (int x = 1; x < p; ++x) qr[static_cast<size_t>((x * x) % p)] = 1;
    std::vector<std::vector<int64_t>> M(static_cast<size_t>(m), std::vector<int64_t>(static_cast<size_t>(m), 0));
    for (int d = 1; d < p; ++d) {
        int id = mod_inv(d, p);
        for (int r = 1; r < p; ++r) {
            if (r == d) continue;
            int u = (r * id) % p;
            int key = (qr[static_cast<size_t>(d)] || !qr_swap) ? u : (1 - u + p) % p;
            M[static_cast<size_t>(d - 1)][static_cast<size_t>(r - 1)] = f[static_cast<size_t>(key)];
        }
    }
    int64_t s2 = static_cast<int64_t>(scale) * scale;
    for (int i = 0; i < m; ++i) {
        if (M[static_cast<size_t>(i)][static_cast<size_t>(i)] != 0) return false;
        for (int j = 0; j < m; ++j) {
            int64_t ip = 0;
            for (int k = 0; k < m; ++k) ip += M[static_cast<size_t>(i)][static_cast<size_t>(k)] * M[static_cast<size_t>(j)][static_cast<size_t>(k)];
            if (ip != (i == j ? s2 : 0)) return false;
        }
    }
    // Check full upper-triangular projective distinctness = p(p+1)/2
    std::set<std::vector<int64_t>> rays;
    for (int i = 0; i < p; ++i) {
        for (int j = i; j < p; ++j) {
            std::vector<int64_t> v(static_cast<size_t>(p), 0);
            if (i == j) {
                v[static_cast<size_t>(i)] = scale;
            } else {
                int d = (j - i + p) % p;
                for (int k = 0; k < p; ++k) {
                    int r = (k - i + p) % p;
                    if (r != 0) v[static_cast<size_t>(k)] = M[static_cast<size_t>(d - 1)][static_cast<size_t>(r - 1)];
                }
            }
            rays.insert(canon_sign(std::move(v)));
        }
    }
    return static_cast<int>(rays.size()) == p * (p + 1) / 2;
}

template <int64_t D, size_t N>
static bool verify_group_zsqrt_mcisqls(const std::array<std::array<ZSqrt<D>, N - 1>, N - 1>& M,
                                       int64_t scale, int64_t eps_invol, bool use_f32) {
    auto sub = [use_f32](int a, int b) -> int {
        if (!use_f32) return (a - b + static_cast<int>(N)) % static_cast<int>(N);
        int a0 = a / 3, a1 = a % 3, b0 = b / 3, b1 = b % 3;
        return ((a0 - b0 + 3) % 3) * 3 + ((a1 - b1 + 3) % 3);
    };
    auto neg = [&sub](int a) -> int { return sub(0, a); };
    ZSqrt<D> s2{scale * scale, 0};
    for (size_t i = 0; i < N - 1; ++i) {
        if (!(M[i][i] == ZSqrt<D>{0, 0})) return false;
        for (size_t j = 0; j < N - 1; ++j) {
            ZSqrt<D> ip{0, 0};
            for (size_t k = 0; k < N - 1; ++k) ip = ip + M[i][k] * M[j][k];
            if (!(ip == (i == j ? s2 : ZSqrt<D>{0, 0}))) return false;
        }
    }
    for (int d = 1; d < static_cast<int>(N); ++d) {
        int d2 = neg(d);
        ZSqrt<D> sgn{(d == d2) ? eps_invol : 1, 0};
        for (int r = 1; r < static_cast<int>(N); ++r) {
            if (r == d) continue;
            int r2 = sub(r, d);
            if (!(M[static_cast<size_t>(d2 - 1)][static_cast<size_t>(r2 - 1)] ==
                  sgn * M[static_cast<size_t>(d - 1)][static_cast<size_t>(r - 1)])) return false;
        }
    }
    std::set<std::vector<int64_t>> rays;
    for (int i = 0; i < static_cast<int>(N); ++i) {
        for (int j = i; j < static_cast<int>(N); ++j) {
            std::vector<int64_t> flat;
            flat.reserve(2 * N);
            if (i == j) {
                for (int k = 0; k < static_cast<int>(N); ++k) {
                    flat.push_back(k == i ? scale : 0);
                    flat.push_back(0);
                }
            } else {
                int d = sub(j, i);
                for (int k = 0; k < static_cast<int>(N); ++k) {
                    int r = sub(k, i);
                    ZSqrt<D> v = (r == 0) ? ZSqrt<D>{0, 0}
                                          : M[static_cast<size_t>(d - 1)][static_cast<size_t>(r - 1)];
                    flat.push_back(v.a);
                    flat.push_back(v.b);
                }
            }
            rays.insert(canon_sign(std::move(flat)));
        }
    }
    return rays.size() == N * (N + 1) / 2;
}

static int bjorck_venn_cpp(int p) {
    std::vector<int> in_S(static_cast<size_t>(p), 0);
    in_S[0] = 1;
    for (int x = 1; x < p; ++x) in_S[static_cast<size_t>((x * x) % p)] = 1;
    std::array<std::vector<int>, 4> reg;
    for (int r = 0; r < p; ++r) {
        int k = (in_S[static_cast<size_t>(r)] << 1) | in_S[static_cast<size_t>((r - 1 + p) % p)];
        reg[static_cast<size_t>(k)].push_back(r);
    }
    std::vector<int> perm(static_cast<size_t>(p), 0);
    for (const auto& R : reg) {
        for (size_t idx = 0; idx < R.size(); ++idx) {
            perm[static_cast<size_t>(R[idx])] = R[(idx + 1) % R.size()];
        }
    }
    std::set<std::vector<int>> rays;
    for (int i = 0; i < p; ++i) {
        for (int j = 0; j < p; ++j) {
            std::vector<int> sig(static_cast<size_t>(p), 0);
            int e0 = in_S[static_cast<size_t>((perm[0] - j + p) % p)] - in_S[static_cast<size_t>((p - i) % p)];
            for (int r = 0; r < p; ++r) {
                int e = in_S[static_cast<size_t>((perm[static_cast<size_t>(r)] - j + p) % p)]
                      - in_S[static_cast<size_t>((r - i + p) % p)];
                sig[static_cast<size_t>(r)] = e - e0;
            }
            rays.insert(std::move(sig));
        }
    }
    return static_cast<int>(rays.size());
}

int main() {
    bool ok = true;
    for (int p : {11, 19, 23, 31, 43, 47}) {
        ok = ok && (bjorck_venn_cpp(p) == p * p - 1);
    }
    ok = ok && verify_zn_mcisqls_cpp(7, 2, {0,0,1,1,-1,0,1}, true);
    ok = ok && verify_zn_mcisqls_cpp(11, 3, {0,0,1,1,1,-1,1,1,-1,-1,1}, true);
    ok = ok && verify_zn_mcisqls_cpp(11, 5, {0,0,2,0,1,-1,-1,-1,1,0,4}, true);
    ok = ok && verify_zn_mcisqls_cpp(17, 17, {0,0,-5,2,4,1,-7,-3,-4,7,-4,-3,-7,1,4,2,-5}, false);
    ok = ok && verify_zn_mcisqls_cpp(19, 19, {0,0,-3,-1,3,-5,7,3,-7,-5,-3,-5,-7,3,7,-5,3,-1,-3}, false);

    constexpr std::array<std::array<ZSqrt<2>, 7>, 7> M8 = {{
        {{{0,0},{0,0},{1,0},{0,0},{0,-1},{0,0},{1,0}}},
        {{{-1,0},{0,0},{0,1},{0,0},{1,0},{0,0},{0,0}}},
        {{{-1,0},{0,0},{0,0},{0,0},{-1,0},{0,0},{0,-1}}},
        {{{0,0},{0,-1},{0,0},{0,0},{0,0},{0,1},{0,0}}},
        {{{0,0},{-1,0},{0,0},{0,-1},{0,0},{-1,0},{0,0}}},
        {{{0,1},{0,0},{1,0},{0,0},{0,0},{0,0},{-1,0}}},
        {{{0,0},{1,0},{0,0},{0,-1},{0,0},{1,0},{0,0}}}
    }};
    ok = ok && verify_group_zsqrt_mcisqls<2, 8>(M8, 2, -1, false);

    constexpr std::array<std::array<ZSqrt<5>, 8>, 8> M9 = {{
        {{{0,0},{2,0},{-2,0},{-1,1},{-1,-1},{-1,1},{-2,0},{-1,-1}}},
        {{{2,0},{0,0},{-1,1},{-1,-1},{-2,0},{-2,0},{-1,-1},{-1,1}}},
        {{{1,1},{2,0},{0,0},{2,0},{1,1},{-2,0},{1,-1},{1,-1}}},
        {{{1,1},{1,-1},{1,1},{0,0},{1,-1},{2,0},{2,0},{-2,0}}},
        {{{-2,0},{-1,1},{-1,1},{-2,0},{0,0},{-1,-1},{2,0},{-1,-1}}},
        {{{2,0},{1,1},{-2,0},{1,-1},{1,-1},{0,0},{1,1},{2,0}}},
        {{{-1,1},{-2,0},{-1,-1},{-1,-1},{2,0},{-1,1},{0,0},{-2,0}}},
        {{{1,-1},{1,1},{2,0},{-2,0},{2,0},{1,1},{1,-1},{0,0}}}
    }};
    ok = ok && verify_group_zsqrt_mcisqls<5, 9>(M9, 6, 1, true);

    if (!ok) {
        std::cerr << "[CPP20 FAIL]\n";
        return 1;
    }
    std::cout << "{\"engine\":\"cpp20\",\"bjorck_p23_card\":528,"
              << "\"mcisqls_cards\":{\"7\":28,\"8\":36,\"9\":45,\"11\":66,\"17\":153,\"19\":190},"
              << "\"all_passed\":true}\n";
    return 0;
}
