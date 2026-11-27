// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//! Independent zero-dependency Rust exact algebraic verifier (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ZSqrt<const D: i64> {
    a: i64,
    b: i64,
}

impl<const D: i64> ZSqrt<D> {
    const ZERO: Self = Self { a: 0, b: 0 };
    const fn new(a: i64, b: i64) -> Self {
        Self { a, b }
    }
    const fn add(self, o: Self) -> Self {
        Self { a: self.a + o.a, b: self.b + o.b }
    }
    const fn mul(self, o: Self) -> Self {
        Self {
            a: self.a * o.a + D * self.b * o.b,
            b: self.a * o.b + self.b * o.a,
        }
    }
}

fn paley_indicator(p: usize) -> Vec<i8> {
    let mut in_s = vec![0i8; p];
    in_s[0] = 1;
    for x in 1..p {
        in_s[(x * x) % p] = 1;
    }
    in_s
}

fn cyclic_venn_perm(p: usize) -> Vec<usize> {
    let in_s = paley_indicator(p);
    let mut regions: [Vec<usize>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for r in 0..p {
        let key = ((in_s[r] as usize) << 1) | (in_s[(r + p - 1) % p] as usize);
        regions[key].push(r);
    }
    let mut perm = vec![0usize; p];
    for reg in &regions {
        for idx in 0..reg.len() {
            perm[reg[idx]] = reg[(idx + 1) % reg.len()];
        }
    }
    perm
}

fn bjorck_exact_cardinality(p: usize, perm: &[usize]) -> usize {
    let in_s = paley_indicator(p);
    let mut rays: BTreeSet<Vec<i8>> = BTreeSet::new();
    for i in 0..p {
        for j in 0..p {
            let e0 = in_s[(perm[0] + p - j) % p] - in_s[(p - i) % p];
            let sig: Vec<i8> = (0..p)
                .map(|r| (in_s[(perm[r] + p - j) % p] - in_s[(r + p - i) % p]) - e0)
                .collect();
            rays.insert(sig);
        }
    }
    rays.len()
}

fn mod_inv(a: usize, p: usize) -> usize {
    for x in 1..p {
        if (a * x) % p == 1 {
            return x;
        }
    }
    unreachable!("p must be prime")
}

fn canon_sign(mut v: Vec<i64>) -> Vec<i64> {
    for &x in &v {
        if x > 0 {
            return v;
        }
        if x < 0 {
            for y in &mut v {
                *y = -*y;
            }
            return v;
        }
    }
    v
}

fn verify_zn_mcisqls(p: usize, scale: i64, f: &[i64], qr_swap: bool) -> Result<usize, String> {
    let m = p - 1;
    let mut qr = vec![false; p];
    for x in 1..p {
        qr[(x * x) % p] = true;
    }
    let mut mat = vec![vec![0i64; m]; m];
    for d in 1..p {
        let id = mod_inv(d, p);
        for r in 1..p {
            if r == d {
                continue;
            }
            let u = (r * id) % p;
            let key = if qr[d] || !qr_swap { u } else { (1 + p - u) % p };
            mat[d - 1][r - 1] = f[key];
        }
    }
    let s2 = scale * scale;
    for i in 0..m {
        if mat[i][i] != 0 {
            return Err(format!("p={p}: nonzero diagonal at {i}"));
        }
        for j in 0..m {
            let ip: i64 = (0..m).map(|k| mat[i][k] * mat[j][k]).sum();
            let tgt = if i == j { s2 } else { 0 };
            if ip != tgt {
                return Err(format!("p={p}: gram({i},{j})={ip} != {tgt}"));
            }
        }
    }
    for d in 1..p {
        let d2 = (p - d) % p;
        for r in 1..p {
            if r == d {
                continue;
            }
            let r2 = (r + p - d) % p;
            if mat[d2 - 1][r2 - 1] != mat[d - 1][r - 1] {
                return Err(format!("p={p}: symmetry fail at ({d},{r})"));
            }
        }
    }
    let mut rays: BTreeSet<Vec<i64>> = BTreeSet::new();
    for i in 0..p {
        for j in i..p {
            let mut v = vec![0i64; p];
            if i == j {
                v[i] = scale;
            } else {
                let d = (j + p - i) % p;
                for (k, slot) in v.iter_mut().enumerate() {
                    let r = (k + p - i) % p;
                    if r != 0 {
                        *slot = mat[d - 1][r - 1];
                    }
                }
            }
            rays.insert(canon_sign(v));
        }
    }
    let tgt = p * (p + 1) / 2;
    if rays.len() != tgt {
        return Err(format!("p={p}: card {} != {tgt}", rays.len()));
    }
    Ok(rays.len())
}

fn verify_mcisqls_8() -> Result<usize, String> {
    let raw: [[(i64, i64); 7]; 7] = [
        [(0,0),(0,0),(1,0),(0,0),(0,-1),(0,0),(1,0)],
        [(-1,0),(0,0),(0,1),(0,0),(1,0),(0,0),(0,0)],
        [(-1,0),(0,0),(0,0),(0,0),(-1,0),(0,0),(0,-1)],
        [(0,0),(0,-1),(0,0),(0,0),(0,0),(0,1),(0,0)],
        [(0,0),(-1,0),(0,0),(0,-1),(0,0),(-1,0),(0,0)],
        [(0,1),(0,0),(1,0),(0,0),(0,0),(0,0),(-1,0)],
        [(0,0),(1,0),(0,0),(0,-1),(0,0),(1,0),(0,0)],
    ];
    let m: Vec<Vec<ZSqrt<2>>> = raw
        .iter()
        .map(|row| row.iter().map(|&(a, b)| ZSqrt::new(a, b)).collect())
        .collect();
    for i in 0..7 {
        if m[i][i] != ZSqrt::ZERO {
            return Err("MCISQLS(8) nonzero diag".into());
        }
        for j in 0..7 {
            let ip = (0..7).fold(ZSqrt::<2>::ZERO, |acc, k| acc.add(m[i][k].mul(m[j][k])));
            let tgt = if i == j { ZSqrt::new(4, 0) } else { ZSqrt::ZERO };
            if ip != tgt {
                return Err(format!("MCISQLS(8) ortho fail ({i},{j})"));
            }
        }
    }
    let mut rays: BTreeSet<Vec<i64>> = BTreeSet::new();
    for i in 0..8 {
        for j in i..8 {
            let mut flat = Vec::with_capacity(16);
            if i == j {
                for k in 0..8 {
                    flat.push(if k == i { 2 } else { 0 });
                    flat.push(0);
                }
            } else {
                let d = (j + 8 - i) % 8;
                for k in 0..8 {
                    let r = (k + 8 - i) % 8;
                    let v = if r == 0 { ZSqrt::ZERO } else { m[d - 1][r - 1] };
                    flat.push(v.a);
                    flat.push(v.b);
                }
            }
            rays.insert(canon_sign(flat));
        }
    }
    if rays.len() != 36 {
        return Err(format!("MCISQLS(8) card {} != 36", rays.len()));
    }
    Ok(rays.len())
}

fn verify_mcisqls_9() -> Result<usize, String> {
    let raw: [[(i64, i64); 8]; 8] = [
        [(0,0),(2,0),(-2,0),(-1,1),(-1,-1),(-1,1),(-2,0),(-1,-1)],
        [(2,0),(0,0),(-1,1),(-1,-1),(-2,0),(-2,0),(-1,-1),(-1,1)],
        [(1,1),(2,0),(0,0),(2,0),(1,1),(-2,0),(1,-1),(1,-1)],
        [(1,1),(1,-1),(1,1),(0,0),(1,-1),(2,0),(2,0),(-2,0)],
        [(-2,0),(-1,1),(-1,1),(-2,0),(0,0),(-1,-1),(2,0),(-1,-1)],
        [(2,0),(1,1),(-2,0),(1,-1),(1,-1),(0,0),(1,1),(2,0)],
        [(-1,1),(-2,0),(-1,-1),(-1,-1),(2,0),(-1,1),(0,0),(-2,0)],
        [(1,-1),(1,1),(2,0),(-2,0),(2,0),(1,1),(1,-1),(0,0)],
    ];
    let m: Vec<Vec<ZSqrt<5>>> = raw
        .iter()
        .map(|row| row.iter().map(|&(a, b)| ZSqrt::new(a, b)).collect())
        .collect();
    let f32_sub = |a: usize, b: usize| -> usize {
        (((a / 3) + 3 - (b / 3)) % 3) * 3 + (((a % 3) + 3 - (b % 3)) % 3)
    };
    for i in 0..8 {
        if m[i][i] != ZSqrt::ZERO {
            return Err("MCISQLS(9) nonzero diag".into());
        }
        for j in 0..8 {
            let ip = (0..8).fold(ZSqrt::<5>::ZERO, |acc, k| acc.add(m[i][k].mul(m[j][k])));
            let tgt = if i == j { ZSqrt::new(36, 0) } else { ZSqrt::ZERO };
            if ip != tgt {
                return Err(format!("MCISQLS(9) ortho fail ({i},{j})"));
            }
        }
    }
    let mut rays: BTreeSet<Vec<i64>> = BTreeSet::new();
    for i in 0..9 {
        for j in i..9 {
            let mut flat = Vec::with_capacity(18);
            if i == j {
                for k in 0..9 {
                    flat.push(if k == i { 6 } else { 0 });
                    flat.push(0);
                }
            } else {
                let d = f32_sub(j, i);
                for k in 0..9 {
                    let r = f32_sub(k, i);
                    let v = if r == 0 { ZSqrt::ZERO } else { m[d - 1][r - 1] };
                    flat.push(v.a);
                    flat.push(v.b);
                }
            }
            rays.insert(canon_sign(flat));
        }
    }
    if rays.len() != 45 {
        return Err(format!("MCISQLS(9) card {} != 45", rays.len()));
    }
    Ok(rays.len())
}

fn run_all() -> Result<(), String> {
    for p in [11usize, 19, 23, 31, 43, 47] {
        let perm = cyclic_venn_perm(p);
        let c = bjorck_exact_cardinality(p, &perm);
        if c != p * p - 1 {
            return Err(format!("Bjorck p={p}: card {c} != {}", p * p - 1));
        }
    }
    if bjorck_exact_cardinality(7, &[0, 1, 2, 3, 4, 6, 5]) != 41 {
        return Err("Bjorck p=7 card != 41".into());
    }
    verify_zn_mcisqls(7, 2, &[0, 0, 1, 1, -1, 0, 1], true)?;
    verify_mcisqls_8()?;
    verify_mcisqls_9()?;
    verify_zn_mcisqls(11, 3, &[0, 0, 1, 1, 1, -1, 1, 1, -1, -1, 1], true)?;
    verify_zn_mcisqls(11, 5, &[0, 0, 2, 0, 1, -1, -1, -1, 1, 0, 4], true)?;
    verify_zn_mcisqls(17, 17, &[0, 0, -5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5], false)?;
    verify_zn_mcisqls(19, 19, &[0, 0, -3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3], false)?;
    Ok(())
}

fn main() {
    if let Err(e) = run_all() {
        eprintln!("[RUST FAIL] {e}");
        std::process::exit(1);
    }
    println!(
        "{{\"engine\":\"rust-safe\",\"unsafe_code\":\"forbidden\",\"bjorck_p23_card\":528,\"bjorck_p47_card\":2208,\"mcisqls_cards\":{{\"7\":28,\"8\":36,\"9\":45,\"11\":66,\"17\":153,\"19\":190}},\"all_passed\":true}}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_exact_witnesses() {
        run_all().expect("all exact algebraic witnesses must pass");
    }

    #[test]
    fn test_rational_families_exact() {
        for p in -25i64..=25 {
            for q in -25i64..=25 {
                let d7 = p * p + 7 * q * q;
                let a7 = 2 * q * (p - q);
                let b7 = 2 * q * (p + 3 * q);
                let c7 = p * p - q * q;
                assert_eq!(3 * a7 * a7 + b7 * b7 + c7 * c7, d7 * d7);
                assert_eq!(b7 * c7 - a7 * (b7 + c7) - a7 * a7, 0);

                let d11 = p * p + 11 * q * q;
                let c11 = 2 * q * (p + q);
                let a11 = 2 * q * (5 * q - p);
                let b11 = p * p - q * q;
                assert_eq!(5 * c11 * c11 + a11 * a11 + b11 * b11, d11 * d11);
                assert_eq!(a11 * b11 + c11 * (a11 + b11) - 2 * c11 * c11, 0);
            }
        }
    }

    #[test]
    fn test_adversarial_tamper_rejected() {
        assert!(verify_zn_mcisqls(7, 2, &[0, 0, -1, 1, -1, 0, 1], true).is_err());
    }
}
