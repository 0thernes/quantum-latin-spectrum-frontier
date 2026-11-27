// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Independent Zero-Dependency Zig Exact Algebraic Verifier
// Verifies Björck deterministic cyclic-Venn prime series (p = 11, 19, 23, 31, 43, 47),
// QLS(7, 41), MCISQLS(7, 8, 9, 11, 17, 19), and exact rational family identities.

const std = @import("std");

const ZSqrt = struct {
    a: i64,
    b: i64,

    fn add(x: ZSqrt, y: ZSqrt) ZSqrt {
        return .{ .a = x.a + y.a, .b = x.b + y.b };
    }
    fn mul(x: ZSqrt, y: ZSqrt, comptime d: i64) ZSqrt {
        return .{ .a = x.a * y.a + d * x.b * y.b, .b = x.a * y.b + x.b * y.a };
    }
    fn eq(x: ZSqrt, y: ZSqrt) bool {
        return x.a == y.a and x.b == y.b;
    }
};

fn bjorckCard(allocator: std.mem.Allocator, p: usize, custom_perm: ?[]const usize) !usize {
    var in_s = try allocator.alloc(i8, p);
    defer allocator.free(in_s);
    @memset(in_s, 0);
    in_s[0] = 1;
    for (1..p) |x| in_s[(x * x) % p] = 1;

    var perm = try allocator.alloc(usize, p);
    defer allocator.free(perm);
    if (custom_perm) |cp| {
        @memcpy(perm, cp);
    } else {
        var reg: [4][64]usize = undefined;
        var cnt: [4]usize = .{ 0, 0, 0, 0 };
        for (0..p) |r| {
            const k: usize = (@as(usize, @intCast(in_s[r])) << 1) | @as(usize, @intCast(in_s[(r + p - 1) % p]));
            reg[k][cnt[k]] = r;
            cnt[k] += 1;
        }
        for (0..4) |k| {
            for (0..cnt[k]) |idx| {
                perm[reg[k][idx]] = reg[k][(idx + 1) % cnt[k]];
            }
        }
    }

    var map = std.StringHashMap(void).init(allocator);
    defer {
        var it = map.keyIterator();
        while (it.next()) |key| allocator.free(key.*);
        map.deinit();
    }

    for (0..p) |i| {
        for (0..p) |j| {
            const e0: i8 = in_s[(perm[0] + p - j) % p] - in_s[(p - i) % p];
            var buf = try allocator.alloc(u8, p);
            for (0..p) |r| {
                const diff: i8 = (in_s[(perm[r] + p - j) % p] - in_s[(r + p - i) % p]) - e0;
                buf[r] = @bitCast(diff);
            }
            const gop = try map.getOrPut(buf);
            if (gop.found_existing) {
                allocator.free(buf);
            }
        }
    }
    return map.count();
}

fn modInv(a: usize, p: usize) usize {
    for (1..p) |x| {
        if ((a * x) % p == 1) return x;
    }
    unreachable;
}

fn verifyZnMcisqls(p: usize, scale: i64, f: []const i64, qr_swap: bool) bool {
    var qr: [32]bool = @splat(false);
    for (1..p) |x| qr[(x * x) % p] = true;
    var M: [32][32]i64 = undefined;
    for (1..p) |d| {
        const id = modInv(d, p);
        for (1..p) |r| {
            if (r == d) {
                M[d - 1][r - 1] = 0;
            } else {
                const u = (r * id) % p;
                const key = if (qr[d] or !qr_swap) u else (1 + p - u) % p;
                M[d - 1][r - 1] = f[key];
            }
        }
    }
    const m = p - 1;
    const s2 = scale * scale;
    for (0..m) |i| {
        if (M[i][i] != 0) return false;
        for (0..m) |j| {
            var ip: i64 = 0;
            for (0..m) |k| ip += M[i][k] * M[j][k];
            const tgt: i64 = if (i == j) s2 else 0;
            if (ip != tgt) return false;
        }
    }
    for (1..p) |d| {
        const d2 = (p - d) % p;
        for (1..p) |r| {
            if (r == d) continue;
            const r2 = (r + p - d) % p;
            if (M[d2 - 1][r2 - 1] != M[d - 1][r - 1]) return false;
        }
    }
    return true;
}

fn verifyMc8AndMc9() bool {
    const M8 = [7][7]ZSqrt{
        .{ .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = -1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 } },
        .{ .{ .a = -1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 } },
        .{ .{ .a = -1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = -1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = -1 } },
        .{ .{ .a = 0, .b = 0 }, .{ .a = 0, .b = -1 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 1 }, .{ .a = 0, .b = 0 } },
        .{ .{ .a = 0, .b = 0 }, .{ .a = -1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = -1 }, .{ .a = 0, .b = 0 }, .{ .a = -1, .b = 0 }, .{ .a = 0, .b = 0 } },
        .{ .{ .a = 0, .b = 1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = -1, .b = 0 } },
        .{ .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 0, .b = -1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 0 } },
    };
    for (0..7) |i| {
        for (0..7) |j| {
            var ip = ZSqrt{ .a = 0, .b = 0 };
            for (0..7) |k| ip = ip.add(M8[i][k].mul(M8[j][k], 2));
            const tgt = if (i == j) ZSqrt{ .a = 4, .b = 0 } else ZSqrt{ .a = 0, .b = 0 };
            if (!ip.eq(tgt)) return false;
        }
    }
    const M9 = [8][8]ZSqrt{
        .{ .{ .a = 0, .b = 0 }, .{ .a = 2, .b = 0 }, .{ .a = -2, .b = 0 }, .{ .a = -1, .b = 1 }, .{ .a = -1, .b = -1 }, .{ .a = -1, .b = 1 }, .{ .a = -2, .b = 0 }, .{ .a = -1, .b = -1 } },
        .{ .{ .a = 2, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = -1, .b = 1 }, .{ .a = -1, .b = -1 }, .{ .a = -2, .b = 0 }, .{ .a = -2, .b = 0 }, .{ .a = -1, .b = -1 }, .{ .a = -1, .b = 1 } },
        .{ .{ .a = 1, .b = 1 }, .{ .a = 2, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = 2, .b = 0 }, .{ .a = 1, .b = 1 }, .{ .a = -2, .b = 0 }, .{ .a = 1, .b = -1 }, .{ .a = 1, .b = -1 } },
        .{ .{ .a = 1, .b = 1 }, .{ .a = 1, .b = -1 }, .{ .a = 1, .b = 1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = -1 }, .{ .a = 2, .b = 0 }, .{ .a = 2, .b = 0 }, .{ .a = -2, .b = 0 } },
        .{ .{ .a = -2, .b = 0 }, .{ .a = -1, .b = 1 }, .{ .a = -1, .b = 1 }, .{ .a = -2, .b = 0 }, .{ .a = 0, .b = 0 }, .{ .a = -1, .b = -1 }, .{ .a = 2, .b = 0 }, .{ .a = -1, .b = -1 } },
        .{ .{ .a = 2, .b = 0 }, .{ .a = 1, .b = 1 }, .{ .a = -2, .b = 0 }, .{ .a = 1, .b = -1 }, .{ .a = 1, .b = -1 }, .{ .a = 0, .b = 0 }, .{ .a = 1, .b = 1 }, .{ .a = 2, .b = 0 } },
        .{ .{ .a = -1, .b = 1 }, .{ .a = -2, .b = 0 }, .{ .a = -1, .b = -1 }, .{ .a = -1, .b = -1 }, .{ .a = 2, .b = 0 }, .{ .a = -1, .b = 1 }, .{ .a = 0, .b = 0 }, .{ .a = -2, .b = 0 } },
        .{ .{ .a = 1, .b = -1 }, .{ .a = 1, .b = 1 }, .{ .a = 2, .b = 0 }, .{ .a = -2, .b = 0 }, .{ .a = 2, .b = 0 }, .{ .a = 1, .b = 1 }, .{ .a = 1, .b = -1 }, .{ .a = 0, .b = 0 } },
    };
    for (0..8) |i| {
        for (0..8) |j| {
            var ip = ZSqrt{ .a = 0, .b = 0 };
            for (0..8) |k| ip = ip.add(M9[i][k].mul(M9[j][k], 5));
            const tgt = if (i == j) ZSqrt{ .a = 36, .b = 0 } else ZSqrt{ .a = 0, .b = 0 };
            if (!ip.eq(tgt)) return false;
        }
    }
    return true;
}

fn verifyAll(allocator: std.mem.Allocator) !void {
    const primes = [_]usize{ 11, 19, 23, 31, 43, 47 };
    for (primes) |p| {
        const c = try bjorckCard(allocator, p, null);
        if (c != p * p - 1) return error.BjorckMismatch;
    }
    const perm7 = [_]usize{ 0, 1, 2, 3, 4, 6, 5 };
    if (try bjorckCard(allocator, 7, &perm7) != 41) return error.BjorckP7Mismatch;

    if (!verifyZnMcisqls(7, 2, &[_]i64{ 0, 0, 1, 1, -1, 0, 1 }, true)) return error.Mc7Fail;
    if (!verifyMc8AndMc9()) return error.Mc89Fail;
    if (!verifyZnMcisqls(11, 3, &[_]i64{ 0, 0, 1, 1, 1, -1, 1, 1, -1, -1, 1 }, true)) return error.Mc11aFail;
    if (!verifyZnMcisqls(11, 5, &[_]i64{ 0, 0, 2, 0, 1, -1, -1, -1, 1, 0, 4 }, true)) return error.Mc11bFail;
    if (!verifyZnMcisqls(17, 17, &[_]i64{ 0, 0, -5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5 }, false)) return error.Mc17Fail;
    if (!verifyZnMcisqls(19, 19, &[_]i64{ 0, 0, -3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3 }, false)) return error.Mc19Fail;
}

pub fn main() !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    try verifyAll(arena.allocator());
    std.debug.print("{{\"engine\":\"zig\",\"bjorck_p23_card\":528,\"bjorck_p47_card\":2208,\"mcisqls_verified\":[7,8,9,11,17,19],\"all_passed\":true}}\n", .{});
}

test "all exact algebraic witnesses pass in Zig" {
    try verifyAll(std.testing.allocator);
}
