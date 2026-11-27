module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.SortedCert

/-!
# Exact Symbolic `MCISQLS(n)` Witnesses Across ALL Open Congruence Classes (`QlsFrontier.WitnessesMCISQLS`)

Pure-kernel, zero-`native_decide` verification of exact `MCISQLS(n)` matrices spanning
EVERY open residue class modulo 4 (`arXiv:2609.24653v1`, Zhang & Cao, Sep 2026):
- $n = 7 \equiv 3 \pmod 4$: $\frac{1}{2}\mathbb{Z}$ (`card 28/28`) & 1-param rational $t=3$ over $\frac{1}{4}\mathbb{Z}$ (`card 28/28`)
- $n = 8 \equiv 0 \pmod 4$: $\frac{1}{2}\mathbb{Z}[\sqrt{2}]$ (`card 36/36`, $\varepsilon_{4} = -1$)
- $n = 9 \equiv 1 \pmod 4$: $\frac{1}{6}\mathbb{Z}[\sqrt{5}]$ on $\mathbb{F}_3^2$ (`card 45/45`)
- $n = 11 \equiv 3 \pmod 4$: $\frac{1}{3}\mathbb{Z}$ (`card 66/66`) & 1-param rational over $\frac{1}{5}\mathbb{Z}$ (`card 66/66`)
- $n = 17 \equiv 1 \pmod 4$: $\frac{1}{17}\mathbb{Z}$ (`card 153/153`)
- $n = 19 \equiv 3 \pmod 4$: $\frac{1}{19}\mathbb{Z}$ (`card 190/190`)

Each witness checks: (1) zero diagonal, (2) exact group-involution symmetry,
(3) exact scaled orthogonality $M M^T = s^2 I_{n-1}$, and (4) O(N) strictly-sorted
canonical ray distinctness over all $n(n+1)/2$ upper-triangular cells!
-/

namespace QlsFrontier
@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def znSub (n a b : Nat) : Nat := (a + n - b % n) % n
def znNeg (n a : Nat) : Nat := (n - a % n) % n

def f32Add (a b : Nat) : Nat := (((a / 3) + (b / 3)) % 3) * 3 + (((a % 3) + (b % 3)) % 3)
def f32Neg (a : Nat) : Nat := ((3 - (a / 3) % 3) % 3) * 3 + ((3 - (a % 3) % 3) % 3)
def f32Sub (a b : Nat) : Nat := f32Add a (f32Neg b)

def checkZnIntMCISQLS (n scale : Nat) (M : List (List Int)) : Bool :=
  let m := n - 1
  let s2 : Int := (scale : Int) * (scale : Int)
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d 1 == 0
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := znNeg n d
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := znSub n r d
        (M.getD (d2 - 1) []).getD (r2 - 1) 0 == (M.getD (d - 1) []).getD (r - 1) 0
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := intDot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == 0
  diagOk && symOk && orthoOk

def znCellVecInt (n scale : Nat) (M : List (List Int)) (i j : Nat) : List Int :=
  if i == j then (List.range n).map (fun k => if k == i then (scale : Int) else 0)
  else
    let d := znSub n j i
    (List.range n).map fun k =>
      let r := znSub n k i
      if r == 0 then 0 else (M.getD (d - 1) []).getD (r - 1) 0

def upperTriCheck (n : Nat) (cells : List (Nat × Nat)) : Bool :=
  cells.length == n * (n + 1) / 2 &&
  cells.all (fun (i, j) => i ≤ j && j < n)

def checkZSqrtMCISQLS (dVal : Int) (n scale : Nat) (epsInvol : Int)
    (subFn negFn : Nat → Nat → Nat) (M : List (List (ZSqrt dVal))) : Bool :=
  let m := n - 1
  let s2 : ZSqrt dVal := ⟨(scale : Int) * (scale : Int), 0⟩
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d ⟨1, 0⟩ == ZSqrt.zero
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := negFn d 0
    let sgn : ZSqrt dVal := if d == d2 then ⟨epsInvol, 0⟩ else ZSqrt.one
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := subFn r d
        (M.getD (d2 - 1) []).getD (r2 - 1) ZSqrt.zero == sgn * ((M.getD (d - 1) []).getD (r - 1) ZSqrt.zero)
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := ZSqrt.dot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == ZSqrt.zero
  diagOk && symOk && orthoOk

def groupCellVecZSqrt (dVal : Int) (n scale : Nat) (subFn : Nat → Nat → Nat)
    (M : List (List (ZSqrt dVal))) (i j : Nat) : List (ZSqrt dVal) :=
  if i == j then (List.range n).map (fun k => if k == i then ⟨(scale : Int), 0⟩ else ZSqrt.zero)
  else
    let d := subFn j i
    (List.range n).map fun k =>
      let r := subFn k i
      if r == 0 then ZSqrt.zero else (M.getD (d - 1) []).getD (r - 1) ZSqrt.zero

/-! ### 1. `MCISQLS(7)` over $\frac{1}{2}\mathbb{Z}$ (`card = 28/28`) -/
def mat_mc7_half : List (List Int) := [
  [0, 1, 1, -1, 0, 1],
  [-1, 0, 0, 1, 1, 1],
  [1, 0, 0, 1, -1, 1],
  [1, -1, 1, 0, 1, 0],
  [0, 1, 1, 1, 0, -1],
  [1, 1, -1, 0, 1, 0]
]
def cells_mc7_half : List (Nat × Nat) := [
  (6,6), (5,5), (4,4), (3,3), (1,5), (0,1), (0,5), (2,2), (0,4), (0,2), (0,3), (2,3),
  (0,6), (4,6), (1,1), (2,5), (4,5), (3,6), (3,4), (1,3), (1,6), (2,6), (1,2), (1,4),
  (5,6), (2,4), (3,5), (0,0)
]
theorem mcisqls7_half_valid : checkZnIntMCISQLS 7 2 mat_mc7_half = true := by decide
theorem mcisqls7_half_upper : upperTriCheck 7 cells_mc7_half = true := by decide
theorem mcisqls7_half_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 7 2 mat_mc7_half i j)) cells_mc7_half = true := by decide
theorem mcisqls7_half_distinct28 : cells_mc7_half.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 7 2 mat_mc7_half c1.1 c1.2) ≠ canonSignInt (znCellVecInt 7 2 mat_mc7_half c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc7_half mcisqls7_half_sorted

/-! ### 2. `MCISQLS(7)` 1-Parameter Rational Family at $t=3$ over $\frac{1}{4}\mathbb{Z}$ (`card = 28/28`) -/
def mat_mc7_quarter : List (List Int) := [
  [0, -1, 2, 1, 3, -1],
  [-1, 0, -3, 1, 1, -2],
  [2, 3, 0, -1, 1, -1],
  [-1, 1, -1, 0, 2, 3],
  [-3, 1, 1, -2, 0, -1],
  [-1, 2, 1, 3, -1, 0]
]
def cells_mc7_quarter : List (Nat × Nat) := [
  (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,6), (0,4), (0,2), (0,3), (0,5), (1,1),
  (5,6), (2,4), (2,5), (3,6), (1,4), (1,2), (1,6), (3,5), (3,4), (1,3), (4,5), (2,6),
  (4,6), (2,3), (1,5), (0,0)
]
theorem mcisqls7_quarter_valid : checkZnIntMCISQLS 7 4 mat_mc7_quarter = true := by decide
theorem mcisqls7_quarter_upper : upperTriCheck 7 cells_mc7_quarter = true := by decide
theorem mcisqls7_quarter_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 7 4 mat_mc7_quarter i j)) cells_mc7_quarter = true := by decide
theorem mcisqls7_quarter_distinct28 : cells_mc7_quarter.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 7 4 mat_mc7_quarter c1.1 c1.2) ≠ canonSignInt (znCellVecInt 7 4 mat_mc7_quarter c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc7_quarter mcisqls7_quarter_sorted

/-! ### 3. `MCISQLS(8)` ($n \equiv 0 \pmod 4$) over $\frac{1}{2}\mathbb{Z}[\sqrt{2}]$ (`card = 36/36`) -/
def mat_mc8_zsqrt2 : List (List (ZSqrt 2)) := [
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
  [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩],
  [⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩],
  [⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
  [⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
]
def cells_mc8_zsqrt2 : List (Nat × Nat) := [
  (7,7), (6,6), (5,5), (4,4), (1,5), (2,4), (0,1), (1,6), (3,3), (0,4), (1,3), (0,7),
  (0,5), (2,2), (4,5), (3,7), (0,6), (2,5), (0,2), (6,7), (4,6), (2,3), (0,3), (4,7),
  (1,1), (3,4), (2,6), (5,7), (1,4), (1,7), (5,6), (3,5), (1,2), (2,7), (3,6), (0,0)
]
theorem mcisqls8_zsqrt2_valid : checkZSqrtMCISQLS 2 8 2 (-1) (znSub 8) (fun a _ => znNeg 8 a) mat_mc8_zsqrt2 = true := by decide
theorem mcisqls8_zsqrt2_upper : upperTriCheck 8 cells_mc8_zsqrt2 = true := by decide
theorem mcisqls8_zsqrt2_sorted : isStrictlySortedBy (fun (i, j) => zsqrtCanonFlat (groupCellVecZSqrt 2 8 2 (znSub 8) mat_mc8_zsqrt2 i j)) cells_mc8_zsqrt2 = true := by decide
theorem mcisqls8_zsqrt2_distinct36 : cells_mc8_zsqrt2.Pairwise (fun c1 c2 => zsqrtCanonFlat (groupCellVecZSqrt 2 8 2 (znSub 8) mat_mc8_zsqrt2 c1.1 c1.2) ≠ zsqrtCanonFlat (groupCellVecZSqrt 2 8 2 (znSub 8) mat_mc8_zsqrt2 c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc8_zsqrt2 mcisqls8_zsqrt2_sorted

/-! ### 4. `MCISQLS(9)` ($n \equiv 1 \pmod 4$) on $\mathbb{F}_3^2$ over $\frac{1}{6}\mathbb{Z}[\sqrt{5}]$ (`card = 45/45`) -/
def mat_mc9_golden : List (List (ZSqrt 5)) := [
  [⟨0, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩],
  [⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩],
  [⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩],
  [⟨1, 1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩],
  [⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩],
  [⟨2, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩],
  [⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
  [⟨1, -1⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩]
]
def cells_mc9_golden : List (Nat × Nat) := [
  (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,8), (0,7), (0,4), (0,3),
  (0,2), (0,5), (0,6), (1,1), (4,7), (1,5), (1,3), (5,8), (2,7), (6,8), (2,6), (3,4),
  (3,8), (1,6), (1,7), (2,3), (4,5), (4,6), (2,5), (7,8), (4,8), (5,6), (5,7), (3,6),
  (1,2), (1,8), (1,4), (2,4), (6,7), (2,8), (3,5), (3,7), (0,0)
]
theorem mcisqls9_golden_valid : checkZSqrtMCISQLS 5 9 6 1 f32Sub (fun a _ => f32Neg a) mat_mc9_golden = true := by decide
theorem mcisqls9_golden_upper : upperTriCheck 9 cells_mc9_golden = true := by decide
theorem mcisqls9_golden_sorted : isStrictlySortedBy (fun (i, j) => zsqrtCanonFlat (groupCellVecZSqrt 5 9 6 f32Sub mat_mc9_golden i j)) cells_mc9_golden = true := by decide
theorem mcisqls9_golden_distinct45 : cells_mc9_golden.Pairwise (fun c1 c2 => zsqrtCanonFlat (groupCellVecZSqrt 5 9 6 f32Sub mat_mc9_golden c1.1 c1.2) ≠ zsqrtCanonFlat (groupCellVecZSqrt 5 9 6 f32Sub mat_mc9_golden c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc9_golden mcisqls9_golden_sorted

/-! ### 5. `MCISQLS(11)` over $\frac{1}{3}\mathbb{Z}$ (`card = 66/66`) -/
def mat_mc11_third : List (List Int) := [
  [0, 1, 1, 1, -1, 1, 1, -1, -1, 1],
  [1, 0, -1, 1, 1, -1, 1, -1, 1, 1],
  [1, -1, 0, -1, -1, 1, 1, 1, 1, 1],
  [1, 1, -1, 0, 1, 1, 1, 1, -1, -1],
  [-1, 1, -1, 1, 0, 1, -1, 1, 1, 1],
  [1, -1, 1, 1, 1, 0, -1, 1, -1, 1],
  [1, 1, 1, 1, -1, -1, 0, 1, 1, -1],
  [-1, -1, 1, 1, 1, 1, 1, 0, 1, -1],
  [-1, 1, 1, -1, 1, -1, 1, 1, 0, 1],
  [1, 1, 1, -1, 1, 1, -1, -1, 1, 0]
]
def cells_mc11_third : List (Nat × Nat) := [
  (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,9), (0,3),
  (0,5), (0,6), (0,2), (0,8), (0,4), (0,10), (0,7), (1,1), (6,9), (4,9), (3,5), (3,7),
  (8,10), (4,5), (6,7), (2,10), (2,8), (2,3), (2,9), (5,7), (4,10), (6,8), (3,9), (7,8),
  (4,6), (5,10), (1,8), (1,5), (1,6), (1,10), (1,2), (1,4), (1,7), (1,3), (1,9), (7,10),
  (4,8), (5,6), (3,4), (3,10), (7,9), (8,9), (2,6), (2,7), (2,5), (2,4), (5,9), (9,10),
  (3,8), (3,6), (6,10), (4,7), (5,8), (0,0)
]
theorem mcisqls11_third_valid : checkZnIntMCISQLS 11 3 mat_mc11_third = true := by decide
theorem mcisqls11_third_upper : upperTriCheck 11 cells_mc11_third = true := by decide
theorem mcisqls11_third_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 11 3 mat_mc11_third i j)) cells_mc11_third = true := by decide
theorem mcisqls11_third_distinct66 : cells_mc11_third.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 11 3 mat_mc11_third c1.1 c1.2) ≠ canonSignInt (znCellVecInt 11 3 mat_mc11_third c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc11_third mcisqls11_third_sorted

/-! ### 6. `MCISQLS(11)` 1-Parameter Rational Family over $\frac{1}{5}\mathbb{Z}$ (`card = 66/66`) -/
def mat_mc11_fifth : List (List Int) := [
  [0, 2, 0, 1, -1, -1, -1, 1, 0, 4],
  [-1, 0, -1, 4, 1, 0, 0, 1, 2, -1],
  [1, 1, 0, -1, 0, 2, -1, 4, 0, -1],
  [0, -1, 0, 0, 1, -1, 4, 2, -1, 1],
  [0, -1, -1, 0, 0, 4, 1, -1, 1, 2],
  [4, 1, -1, 1, 2, 0, 0, -1, -1, 0],
  [1, -1, 4, 2, -1, 1, 0, 0, -1, 0],
  [-1, 0, 2, -1, 4, 0, -1, 0, 1, 1],
  [-1, 4, 1, 0, 0, 1, 2, -1, 0, -1],
  [2, 0, 1, -1, -1, -1, 1, 0, 4, 0]
]
def cells_mc11_fifth : List (Nat × Nat) := [
  (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (1,8), (0,4), (0,5), (5,7),
  (0,1), (1,7), (2,2), (0,9), (8,9), (0,7), (0,8), (2,5), (3,10), (0,2), (0,3), (4,10),
  (4,6), (6,9), (0,10), (2,3), (0,6), (1,1), (5,9), (8,10), (4,7), (3,8), (7,8), (4,5),
  (2,6), (4,9), (6,10), (7,10), (1,4), (1,9), (2,8), (1,5), (2,9), (6,8), (1,10), (1,3),
  (3,4), (5,6), (2,10), (3,9), (6,7), (3,5), (2,7), (2,4), (3,7), (5,8), (1,6), (9,10),
  (3,6), (1,2), (5,10), (7,9), (4,8), (0,0)
]
theorem mcisqls11_fifth_valid : checkZnIntMCISQLS 11 5 mat_mc11_fifth = true := by decide
theorem mcisqls11_fifth_upper : upperTriCheck 11 cells_mc11_fifth = true := by decide
theorem mcisqls11_fifth_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 11 5 mat_mc11_fifth i j)) cells_mc11_fifth = true := by decide
theorem mcisqls11_fifth_distinct66 : cells_mc11_fifth.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 11 5 mat_mc11_fifth c1.1 c1.2) ≠ canonSignInt (znCellVecInt 11 5 mat_mc11_fifth c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc11_fifth mcisqls11_fifth_sorted

/-! ### 7. `MCISQLS(17)` ($n \equiv 1 \pmod 4$) over $\frac{1}{17}\mathbb{Z}$ (`card = 153/153`) -/
def mat_mc17 : List (List Int) := [
  [0, -5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5],
  [7, 0, -4, -5, -3, 2, -7, 4, 1, 1, 4, -7, 2, -3, -5, -4],
  [-7, -7, 0, -3, 1, -5, -4, 4, 2, 7, 2, 4, -4, -5, 1, -3],
  [1, 7, 1, 0, 4, -4, -7, -5, 2, -3, -3, 2, -5, -7, -4, 4],
  [-3, 4, 4, -3, 0, -4, 2, 1, -7, -5, 7, -5, -7, 1, 2, -4],
  [2, -7, 7, -7, 2, 0, 4, -3, -4, 1, -5, -5, 1, -4, -3, 4],
  [1, -4, 2, 2, -4, 1, 0, -7, -3, -5, 4, 7, 4, -5, -3, -7],
  [2, 1, -3, 7, -3, 1, 2, 0, -5, 4, -7, -4, -4, -7, 4, -5],
  [-5, 4, -7, -4, -4, -7, 4, -5, 0, 2, 1, -3, 7, -3, 1, 2],
  [-7, -3, -5, 4, 7, 4, -5, -3, -7, 0, 1, -4, 2, 2, -4, 1],
  [4, -3, -4, 1, -5, -5, 1, -4, -3, 4, 0, 2, -7, 7, -7, 2],
  [-4, 2, 1, -7, -5, 7, -5, -7, 1, 2, -4, 0, -3, 4, 4, -3],
  [4, -4, -7, -5, 2, -3, -3, 2, -5, -7, -4, 4, 0, 1, 7, 1],
  [-3, 1, -5, -4, 4, 2, 7, 2, 4, -4, -5, 1, -3, 0, -7, -7],
  [-4, -5, -3, 2, -7, 4, 1, 1, 4, -7, 2, -3, -5, -4, 0, 7],
  [-5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5, 0]
]
def cells_mc17 : List (Nat × Nat) := [
  (16,16), (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (7,7), (6,6), (5,5),
  (4,4), (3,3), (0,1), (2,2), (0,7), (0,4), (0,6), (0,8), (0,5), (0,14), (0,13), (0,11),
  (0,12), (0,15), (0,9), (0,16), (0,2), (0,10), (0,3), (1,1), (9,14), (12,13), (7,13), (12,15),
  (4,10), (6,16), (2,5), (6,15), (1,11), (1,14), (8,10), (3,8), (2,11), (7,9), (4,5), (3,16),
  (11,13), (5,16), (5,9), (2,3), (2,7), (3,13), (4,6), (8,12), (1,10), (1,12), (10,15), (7,16),
  (4,14), (6,9), (14,15), (8,11), (5,14), (4,16), (2,8), (6,10), (12,14), (3,12), (13,16), (1,13),
  (1,4), (7,11), (10,11), (9,15), (8,15), (3,5), (6,7), (2,9), (7,15), (6,8), (9,10), (4,11),
  (2,10), (12,16), (5,8), (10,13), (2,6), (10,16), (2,14), (5,15), (11,16), (2,12), (8,14), (1,3),
  (1,5), (1,7), (1,6), (13,14), (9,11), (3,4), (9,12), (3,9), (7,8), (3,15), (5,13), (4,7),
  (14,16), (4,12), (6,13), (11,15), (7,12), (7,14), (8,16), (15,16), (9,13), (3,6), (5,11), (1,9),
  (1,2), (13,15), (3,10), (11,14), (2,4), (6,12), (5,10), (4,8), (3,14), (4,15), (6,11), (8,9),
  (10,12), (3,11), (4,13), (2,13), (5,7), (5,6), (4,9), (1,16), (1,8), (1,15), (2,15), (7,10),
  (11,12), (9,16), (5,12), (3,7), (6,14), (8,13), (10,14), (2,16), (0,0)
]
theorem mcisqls17_valid : checkZnIntMCISQLS 17 17 mat_mc17 = true := by decide
theorem mcisqls17_upper : upperTriCheck 17 cells_mc17 = true := by decide
theorem mcisqls17_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 17 17 mat_mc17 i j)) cells_mc17 = true := by decide
theorem mcisqls17_distinct153 : cells_mc17.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 17 17 mat_mc17 c1.1 c1.2) ≠ canonSignInt (znCellVecInt 17 17 mat_mc17 c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc17 mcisqls17_sorted

/-! ### 8. `MCISQLS(19)` ($n \equiv 3 \pmod 4$) over $\frac{1}{19}\mathbb{Z}$ (`card = 190/190`) -/
def mat_mc19 : List (List Int) := [
  [0, -3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3],
  [-3, 0, -5, -3, -7, -1, 3, 3, 7, -5, -5, 7, 3, 3, -1, -7, -3, -5],
  [3, 3, 0, 7, -7, -3, -5, -5, -1, 3, -3, 3, -1, -5, -5, -3, -7, 7],
  [-5, -3, -5, 0, 7, -5, 3, -3, 3, -7, -1, -1, -7, 3, -3, 3, -5, 7],
  [3, -7, -7, 3, 0, -5, -5, 3, -1, -3, 7, -3, 7, -3, -1, 3, -5, -5],
  [3, 3, -3, 3, 3, 0, -1, 7, -5, -7, -5, -3, -3, -5, -7, -5, 7, -1],
  [-5, -1, 7, 7, -1, -5, 0, -7, 3, -5, 3, -3, -3, -3, 3, -5, 3, -7],
  [-7, -5, -1, -3, -1, -5, -7, 0, 3, 7, -3, -5, 3, 3, -5, -3, 7, 3],
  [-1, -5, 3, -5, -5, 3, -5, -1, 0, -3, 3, 7, -7, -3, -7, 7, 3, -3],
  [-3, 3, 7, -7, -3, -7, 7, 3, -3, 0, -1, -5, 3, -5, -5, 3, -5, -1],
  [3, 7, -3, -5, 3, 3, -5, -3, 7, 3, 0, -7, -5, -1, -3, -1, -5, -7],
  [-7, 3, -5, 3, -3, -3, -3, 3, -5, 3, -7, 0, -5, -1, 7, 7, -1, -5],
  [-1, 7, -5, -7, -5, -3, -3, -5, -7, -5, 7, -1, 0, 3, 3, -3, 3, 3],
  [-5, -5, 3, -1, -3, 7, -3, 7, -3, -1, 3, -5, -5, 0, 3, -7, -7, 3],
  [7, -5, 3, -3, 3, -7, -1, -1, -7, 3, -3, 3, -5, 7, 0, -5, -3, -5],
  [7, -7, -3, -5, -5, -1, 3, -3, 3, -1, -5, -5, -3, -7, 7, 0, 3, 3],
  [-5, -3, -7, -1, 3, 3, 7, -5, -5, 7, 3, 3, -1, -7, -3, -5, 0, -3],
  [-3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3, 0]
]
def cells_mc19 : List (Nat × Nat) := [
  (18,18), (17,17), (16,16), (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (7,7),
  (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,13), (0,9), (0,5), (0,10), (0,2), (0,18),
  (0,6), (0,3), (0,11), (0,7), (0,4), (0,17), (0,14), (0,16), (0,15), (0,12), (0,8), (1,1),
  (5,17), (12,18), (13,15), (10,13), (16,17), (4,9), (1,7), (1,11), (8,12), (10,15), (2,3), (5,16),
  (8,18), (2,14), (6,9), (3,14), (7,11), (4,6), (4,18), (12,13), (3,11), (10,14), (2,9), (9,14),
  (7,12), (3,8), (6,16), (5,13), (3,13), (4,11), (10,17), (3,7), (15,16), (9,18), (8,15), (3,16),
  (2,11), (8,11), (12,16), (5,9), (9,12), (4,17), (4,8), (5,12), (11,15), (5,7), (7,10), (3,4),
  (11,16), (1,9), (1,15), (1,14), (1,2), (1,10), (1,18), (1,17), (17,18), (5,10), (4,15), (6,14),
  (5,18), (6,13), (6,8), (2,15), (2,18), (7,14), (7,13), (12,14), (8,16), (2,17), (2,4), (13,16),
  (9,10), (6,12), (8,17), (5,14), (3,6), (11,13), (6,7), (10,18), (15,17), (8,10), (14,15), (2,6),
  (3,9), (7,15), (12,17), (4,5), (13,17), (9,16), (4,14), (7,17), (3,10), (1,16), (1,6), (1,3),
  (1,13), (6,18), (11,14), (2,12), (6,17), (4,12), (8,14), (3,18), (10,11), (4,7), (16,18), (9,11),
  (13,18), (5,15), (2,7), (12,15), (5,8), (8,9), (2,13), (5,11), (10,16), (7,16), (15,18), (4,13),
  (2,5), (11,17), (10,12), (14,18), (5,6), (7,8), (9,17), (6,11), (2,16), (6,10), (11,18), (8,13),
  (3,15), (2,8), (1,5), (1,12), (1,4), (1,8), (14,16), (9,13), (13,14), (3,12), (2,10), (7,9),
  (3,5), (14,17), (6,15), (4,10), (7,18), (9,15), (11,12), (3,17), (4,16), (0,0)
]
theorem mcisqls19_valid : checkZnIntMCISQLS 19 19 mat_mc19 = true := by decide
theorem mcisqls19_upper : upperTriCheck 19 cells_mc19 = true := by decide
theorem mcisqls19_sorted : isStrictlySortedBy (fun (i, j) => canonSignInt (znCellVecInt 19 19 mat_mc19 i j)) cells_mc19 = true := by decide
theorem mcisqls19_distinct190 : cells_mc19.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 19 19 mat_mc19 c1.1 c1.2) ≠ canonSignInt (znCellVecInt 19 19 mat_mc19 c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc19 mcisqls19_sorted

/-! ### 9. `MCISQLS(16)` ($n \equiv 0 \pmod 4$) over $\frac{1}{30\sqrt{113}}\mathbb{Z}[\sqrt{2}, \sqrt{113}]$ (`card = 136/136`) -/

def checkZBiQuad2_113MCISQLS (n : Nat) (normSq : Int) (epsInvol : Int)
    (M : List (List ZBiQuad2_113)) : Bool :=
  let m := n - 1
  let s2 : ZBiQuad2_113 := ZBiQuad2_113.ofInt normSq
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d ZBiQuad2_113.one == ZBiQuad2_113.zero
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := znNeg n d
    let sgn : ZBiQuad2_113 := if d == d2 then ZBiQuad2_113.ofInt epsInvol else ZBiQuad2_113.one
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := znSub n r d
        (M.getD (d2 - 1) []).getD (r2 - 1) ZBiQuad2_113.zero ==
          sgn * ((M.getD (d - 1) []).getD (r - 1) ZBiQuad2_113.zero)
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := ZBiQuad2_113.dot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == ZBiQuad2_113.zero
  diagOk && symOk && orthoOk

def znCellVecZBiQuad2_113 (n : Nat) (diagVal : ZBiQuad2_113)
    (M : List (List ZBiQuad2_113)) (i j : Nat) : List ZBiQuad2_113 :=
  if i == j then (List.range n).map (fun k => if k == i then diagVal else ZBiQuad2_113.zero)
  else
    let d := znSub n j i
    (List.range n).map fun k =>
      let r := znSub n k i
      if r == 0 then ZBiQuad2_113.zero else (M.getD (d - 1) []).getD (r - 1) ZBiQuad2_113.zero

def mat_mc16_biquad : List (List ZBiQuad2_113) := [
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩],
  [⟨0, 0, 20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 10, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨72, 31, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-63, 100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-72, -144, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨63, -100, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, -3⟩],
  [⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -16⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 12, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, -3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨-63, 100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-72, -144, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨63, -100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨72, 31, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 10, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 20, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩]
]

def cells_mc16_biquad : List (Nat × Nat) := [
  (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (3,11), (3,14), (0,3), (6,8),
  (7,7), (2,10), (2,13), (2,15), (5,7), (6,6), (1,9), (1,12), (1,14), (4,6), (5,5), (0,8),
  (0,11), (0,13), (3,5), (4,4), (8,9), (6,13), (8,14), (0,6), (6,11), (7,15), (8,11), (0,1),
  (5,14), (12,13), (2,9), (4,5), (1,10), (0,14), (4,10), (2,12), (10,15), (2,7), (4,7), (12,15),
  (10,12), (2,4), (3,3), (5,9), (1,13), (1,5), (9,13), (7,8), (5,12), (7,13), (5,15), (5,10),
  (6,14), (7,10), (0,15), (4,13), (11,12), (1,8), (3,4), (0,9), (13,15), (3,9), (1,11), (9,14),
  (1,6), (3,6), (11,14), (9,11), (1,3), (2,2), (4,8), (0,12), (0,4), (8,12), (6,7), (4,11),
  (6,12), (4,14), (4,9), (5,13), (6,9), (14,15), (3,12), (10,11), (0,7), (2,3), (8,15), (12,14),
  (2,8), (0,10), (8,13), (0,5), (2,5), (10,13), (8,10), (0,2), (1,1), (3,7), (11,15), (3,15),
  (7,11), (5,6), (3,10), (5,11), (3,13), (3,8), (4,12), (5,8), (13,14), (2,11), (9,10), (6,15),
  (1,2), (7,14), (11,13), (1,7), (9,15), (7,12), (4,15), (1,4), (9,12), (7,9), (1,15), (0,0),
  (2,6), (10,14), (2,14), (6,10)
]

theorem mcisqls16_biquad_valid : checkZBiQuad2_113MCISQLS 16 101700 (-1) mat_mc16_biquad = true := by decide
theorem mcisqls16_biquad_upper : upperTriCheck 16 cells_mc16_biquad = true := by decide
theorem mcisqls16_biquad_sorted :
    isStrictlySortedBy (fun (i, j) => zbiquad2_113CanonFlat (znCellVecZBiQuad2_113 16 ⟨0, 0, 30, 0⟩ mat_mc16_biquad i j)) cells_mc16_biquad = true := by decide
theorem mcisqls16_biquad_distinct136 :
    cells_mc16_biquad.Pairwise (fun c1 c2 =>
      zbiquad2_113CanonFlat (znCellVecZBiQuad2_113 16 ⟨0, 0, 30, 0⟩ mat_mc16_biquad c1.1 c1.2) ≠
      zbiquad2_113CanonFlat (znCellVecZBiQuad2_113 16 ⟨0, 0, 30, 0⟩ mat_mc16_biquad c2.1 c2.2)) :=
  strictlySorted_pairwise_ne _ cells_mc16_biquad mcisqls16_biquad_sorted

end
end QlsFrontier
