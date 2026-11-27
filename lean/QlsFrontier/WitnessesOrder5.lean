module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.SortedCert

/-!
# Exact Order-5 Building Blocks (`QlsFrontier.WitnessesOrder5`)

Pure-kernel, zero-`native_decide` verification of our two brand-new exact algebraic
order-5 building blocks that close `QLS(9)` (13/13) and `QLS(11)` (73/73):
1. **Icosahedral Golden-Ratio `POA(5)` (`card = 20/20`)** in $\mathbb{R}^4$ over
   $\frac{1}{4}\mathbb{Z}[\sqrt{5}]$ (scaled by 4, norm squared = 16).
2. **Exact Sparse Maximal `QLS(5, 25)`** in $\mathbb{R}^5$ over
   $\frac{1}{2\sqrt{6}}\mathbb{Z}[\sqrt{6}, \sqrt{10}]$ (scaled by $2\sqrt{6}$, norm squared = 24).
-/

namespace QlsFrontier
@[expose] public section

/-! ### 1. Exact Golden-Ratio `POA(5)` in $\mathbb{R}^4$ (`card = 20/20`) -/

def poa5Grid : List (List (Option (List (ZSqrt 5)))) := [
  [none, some [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], some [⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], some [⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], some [⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
  [some [⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], none, some [⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩], some [⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], some [⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩]],
  [some [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩], some [⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩], none, some [⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩], some [⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩]],
  [some [⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩], some [⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩], some [⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩], none, some [⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩]],
  [some [⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩], some [⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], some [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩], some [⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩], none]
]

def poa5Cell (i j : Nat) : List (ZSqrt 5) :=
  match (poa5Grid.getD i []).getD j none with
  | some v => v
  | none => []

def checkPoa5Ortho : Bool :=
  let rowsOk := (List.range 5).all fun i =>
    (List.range 5).all fun j1 =>
      (List.range 5).all fun j2 =>
        if j1 == i || j2 == i then true
        else
          let ip := ZSqrt.dot (poa5Cell i j1) (poa5Cell i j2)
          if j1 == j2 then ip == ⟨16, 0⟩ else ip == ZSqrt.zero
  let colsOk := (List.range 5).all fun j =>
    (List.range 5).all fun i1 =>
      (List.range 5).all fun i2 =>
        if i1 == j || i2 == j then true
        else
          let ip := ZSqrt.dot (poa5Cell i1 j) (poa5Cell i2 j)
          if i1 == i2 then ip == ⟨16, 0⟩ else ip == ZSqrt.zero
  rowsOk && colsOk

def poa5ActiveCells : List (Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    ((List.range 5).filter (fun j => j != i)).map (fun j => (i, j))

/-- Exhaustive pairwise 2×2-minor non-proportionality check over all 20 cells of `POA(5)`. -/
def checkPoa5Distinct20 : Bool :=
  poa5ActiveCells.length == 20 &&
  poa5ActiveCells.all fun c1 =>
    poa5ActiveCells.all fun c2 =>
      if c1 == c2 then true
      else !(ZSqrt.proportional (poa5Cell c1.1 c1.2) (poa5Cell c2.1 c2.2))

theorem golden_poa5_exact_ortho : checkPoa5Ortho = true := by decide
theorem golden_poa5_card_20 : checkPoa5Distinct20 = true := by decide

/-! ### 2. Exact Sparse Maximal `QLS(5, 25)` over $\frac{1}{2\sqrt{6}}\mathbb{Z}[\sqrt{6}, \sqrt{10}]$ -/

def qls5_25Grid : List (List (List ZBiQuad)) := [
  [[⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩]],
  [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩], [⟨-2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 0⟩,⟨1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨-1, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]],
  [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 0⟩,⟨3, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]],
  [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, -1, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨1, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨3, 0, 0, 0⟩], [⟨2, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨-2, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]],
  [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, 1, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨3, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨1, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨-2, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩], [⟨-2, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩]]
]

def qls5_25Cell (i j : Nat) : List ZBiQuad :=
  (qls5_25Grid.getD i []).getD j []

def checkQls5_25Ortho : Bool :=
  let rowsOk := (List.range 5).all fun i =>
    (List.range 5).all fun j1 =>
      (List.range 5).all fun j2 =>
        let ip := ZBiQuad.dot (qls5_25Cell i j1) (qls5_25Cell i j2)
        if j1 == j2 then ip == ZBiQuad.ofInt 24 else ip == ZBiQuad.zero
  let colsOk := (List.range 5).all fun j =>
    (List.range 5).all fun i1 =>
      (List.range 5).all fun i2 =>
        let ip := ZBiQuad.dot (qls5_25Cell i1 j) (qls5_25Cell i2 j)
        if i1 == i2 then ip == ZBiQuad.ofInt 24 else ip == ZBiQuad.zero
  rowsOk && colsOk

def qls5AllCells : List (Nat × Nat) :=
  (List.range 5).flatMap fun i => (List.range 5).map (fun j => (i, j))

/-- Exhaustive pairwise 2×2-minor non-proportionality check over all 25 cells of `QLS(5, 25)`. -/
def checkQls5_25Distinct25 : Bool :=
  qls5AllCells.length == 25 &&
  qls5AllCells.all fun c1 =>
    qls5AllCells.all fun c2 =>
      if c1 == c2 then true
      else !(ZBiQuad.proportional (qls5_25Cell c1.1 c1.2) (qls5_25Cell c2.1 c2.2))

theorem sparse_qls5_25_exact_ortho : checkQls5_25Ortho = true := by decide
theorem sparse_qls5_25_card_25 : checkQls5_25Distinct25 = true := by decide

end
end QlsFrontier
