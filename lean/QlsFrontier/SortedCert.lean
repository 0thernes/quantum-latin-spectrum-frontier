module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.Rings

/-!
# O(N) Strictly-Sorted Distinctness Certificates (`QlsFrontier.SortedCert`)

Provides pure-kernel, zero-`native_decide` strict lexicographic order checks and proves
that a strictly sorted list of keys has pairwise distinct entries, turning $O(N^2)$
cardinality checks (e.g., $528^2$ for `QLS(23, 528)` and $190^2$ for `MCISQLS(19)`) into
$O(N)$ adjacent comparisons that verify in milliseconds across all 6 Lean 4.35.0 kernels.
-/

namespace QlsFrontier
@[expose] public section

/-- Strict lexicographic comparison on `List Int`. -/
def lexLtInt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if x == y then lexLtInt xs ys
    else false

theorem lexLtInt_irrefl (xs : List Int) : lexLtInt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [lexLtInt]
    have hlt : ¬ (x < x) := Int.lt_irrefl x
    simp [hlt, ih]

theorem lexLtInt_trans {a b c : List Int}
    (hab : lexLtInt a b = true) (hbc : lexLtInt b c = true) :
    lexLtInt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLtInt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLtInt] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLtInt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLtInt] at hbc
      | cons z zs =>
        simp only [lexLtInt] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := Int.lt_trans hxy hyz
            simp [hxz]
          · simp [hyz] at hbc
            by_cases hyz_eq : y = z
            · subst hyz_eq; simp [hxy]
            · simp [hyz_eq] at hbc
        · simp [hxy] at hab
          by_cases hxy_eq : x = y
          · subst hxy_eq
            have hab' : lexLtInt xs ys = true := by simpa [Int.lt_irrefl] using hab
            by_cases hyz : x < z
            · simp [hyz]
            · simp [hyz] at hbc
              by_cases hyz_eq : x = z
              · subst hyz_eq
                have hbc' : lexLtInt ys zs = true := by simpa [Int.lt_irrefl] using hbc
                simp only [Int.lt_irrefl, beq_self_eq_true, ↓reduceIte]
                exact ih hab' hbc'
              · simp [hyz_eq] at hbc
          · simp [hxy_eq] at hab

theorem lexLtInt_ne {a b : List Int} (h : lexLtInt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [lexLtInt_irrefl] at h
  exact Bool.false_ne_true h

/-- O(N) adjacency check for strict lexicographic sorting under `key : α → List Int`. -/
def isStrictlySortedBy {α : Type} (key : α → List Int) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lexLtInt (key x) (key y) && isStrictlySortedBy key (y :: rest)

theorem strictlySorted_head_lt {α : Type} (key : α → List Int) (x : α) (xs : List α)
    (hs : isStrictlySortedBy key (x :: xs) = true) :
    ∀ y ∈ xs, lexLtInt (key x) (key y) = true := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    simp only [isStrictlySortedBy, Bool.and_eq_true] at hs
    intro y hy
    cases hy with
    | head => exact hs.1
    | tail _ hmem => exact lexLtInt_trans hs.1 (ih z hs.2 y hmem)

/-- **Master O(N) Distinctness Theorem:** If `isStrictlySortedBy key L = true`, then
    ALL pairs `(x, y)` in `L` have strictly distinct keys (`L.Pairwise (fun x y => key x ≠ key y)`). -/
theorem strictlySorted_pairwise_ne {α : Type} (key : α → List Int) (L : List α)
    (hs : isStrictlySortedBy key L = true) :
    L.Pairwise (fun x y => key x ≠ key y) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    refine List.Pairwise.cons ?_ ?_
    · intro y hy
      exact lexLtInt_ne (strictlySorted_head_lt key x xs hs y hy)
    · cases xs with
      | nil => exact List.Pairwise.nil
      | cons z zs =>
        simp only [isStrictlySortedBy, Bool.and_eq_true] at hs
        exact ih hs.2

/-- Canonical sign orientation for a non-zero integer vector: makes the first non-zero
    entry strictly positive. For equal-norm integer vectors, `canonSignInt u = canonSignInt v`
    iff `u = v ∨ u = -v` iff `u` and `v` lie on the same projective ray! -/
def firstNonZeroSignInt : List Int → Int
  | [] => 1
  | x :: xs =>
    if x > 0 then 1
    else if x < 0 then -1
    else firstNonZeroSignInt xs

def canonSignInt (v : List Int) : List Int :=
  let s := firstNonZeroSignInt v
  v.map (fun x => s * x)

/-- Exact theorem: if `u = v` or `u = -v`, then `canonSignInt u = canonSignInt v`.
    Contrapositively, `canonSignInt u ≠ canonSignInt v → u ≠ v ∧ u ≠ v.map (-·)`. -/
theorem firstNonZeroSignInt_neg (v : List Int) :
    ∀ x ∈ v, x ≠ 0 → firstNonZeroSignInt (v.map (-·)) = -firstNonZeroSignInt v := by
  induction v with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx hne
    simp only [List.map, firstNonZeroSignInt]
    by_cases hp : a > 0
    · simp [hp]; omega
    · by_cases hm : a < 0
      · simp [hp, hm]
      · have ha0 : a = 0 := by omega
        subst ha0
        simp only [Int.neg_zero, gt_iff_lt, Int.lt_irrefl, ↓reduceIte]
        cases hx with
        | head => exact absurd rfl hne
        | tail _ hmem => exact ih x hmem hne

theorem canonSignInt_neg (v : List Int) (hne : ∃ x ∈ v, x ≠ 0) :
    canonSignInt (v.map (-·)) = canonSignInt v := by
  rcases hne with ⟨x, hx, hxne⟩
  unfold canonSignInt
  rw [firstNonZeroSignInt_neg v x hx hxne]
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  grind

/-- Flatten a `List (ZSqrt d)` into `List Int` (`[a0, b0, a1, b1, ...]`) for `lexLtInt` sorting. -/
def zsqrtCanonFlat {d : Int} (v : List (ZSqrt d)) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.a, z.b]))

/-- Flatten a `List ZBiQuad2_113` into `List Int` (`[c0, c1, c2, c3, ...]`) for `lexLtInt` sorting. -/
def zbiquad2_113CanonFlat (v : List ZBiQuad2_113) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.c0, z.c1, z.c2, z.c3]))

/-- Flatten a `List ZCubic13` into `List Int` (`[c0, c1, c2, ...]`) for `lexLtInt` sorting. -/
def zcubic13CanonFlat (v : List ZCubic13) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.c0, z.c1, z.c2]))

/-- Contrapositive of `canonSignInt_neg`: distinct canonical orientations of nonzero vectors
    imply `u ≠ v ∧ u ≠ -v`. Combined with `thm_real_vecs_complex_sameRay_pm1`, this proves
    literal projective distinctness (`¬ SameRay`) in $\mathbb{CP}^{n-1}$! -/
public theorem canonSignInt_ne_imp_ne_and_ne_neg (u v : List Int)
    (hne : ∃ x ∈ v, x ≠ 0) (hdiff : canonSignInt u ≠ canonSignInt v) :
    u ≠ v ∧ u ≠ v.map (-·) := by
  constructor
  · intro heq; subst heq; exact hdiff rfl
  · intro heq; subst heq; exact hdiff (canonSignInt_neg v hne)

end
end QlsFrontier
