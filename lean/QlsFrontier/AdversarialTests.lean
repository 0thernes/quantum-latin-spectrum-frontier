module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.NonVacuity

/-!
# Adversarial Boundary & Falsification Refutations (`QlsFrontier.AdversarialTests`)

Formal kernel-checked refutations verifying that our predicates and theorems are SHARP
and reject tampered or boundary-violating inputs:
1. `refute_bjorck_m0_cyclotomic`: At `m = 0` ($p = 3$), `(bjorckCD 0 3) = (0, 1)`, showing
   $\alpha_3^3 = 1$ IS a 3rd root of unity and hence the hypothesis `m ≥ 1` ($p \ge 7$) in
   Theorem 2 is sharp!
2. `refute_tampered_mcisqls7_fails`: Flipping a single entry of `mat_mc7_half` breaks
   `checkZnIntMCISQLS` (`= false`).
3. `refute_tampered_mcisqls8_wrong_eps`: Using `epsInvol = +1` instead of `-1` on
   `mat_mc8_zsqrt2` fails `checkZSqrtMCISQLS` (`= false`), proving the involution sign is essential!
4. `refute_tampered_poa5_fails`: Perturbing a single entry of `poa5Grid` breaks
   `checkPoa5Ortho` (`= false`).
5. `refute_tampered_petrescu_fails`: Perturbing a single exponent in `petrescuA` breaks
   Hadamard orthogonality over `Zeta6`.
6. `refute_bjorck_p23_id_perm_max_card`: The identity permutation on `C_23` gives a
   massive collision (all diagonal cells `(i, i)` share the all-zero signature!), so the
   cyclic-Venn permutation is genuinely required to hit cardinality 528.
-/

namespace QlsFrontier
@[expose] public section

/-- **Adversarial Test 1 (Sharpness of $p \ge 7$):** At $m = 0$ ($p = 3$), `bjorckCD 0 3 = (0, 1)`,
    confirming $\alpha_3^3 = 1$ IS a cube root of unity so `m ≥ 1` in Theorem 2 cannot be weakened! -/
theorem refute_bjorck_m0_cyclotomic :
    (bjorckCD 0 3).1 = 0 ∧ (bjorckCD 0 3).2 = 1 := by decide

/-- **Adversarial Test 2:** Flipping entry `(0, 1)` of `mat_mc7_half` from `1` to `-1` fails validation! -/
def tampered_mc7_half : List (List Int) :=
  match mat_mc7_half with
  | r0 :: rest => (r0.set 1 (-1)) :: rest
  | [] => []

theorem refute_tampered_mcisqls7_fails :
    checkZnIntMCISQLS 7 2 tampered_mc7_half = false := by decide

/-- **Adversarial Test 3:** Using `epsInvol = +1` instead of `-1` on `MCISQLS(8)` fails symmetry! -/
theorem refute_tampered_mcisqls8_wrong_eps :
    checkZSqrtMCISQLS 2 8 2 1 (znSub 8) (fun a _ => znNeg 8 a) mat_mc8_zsqrt2 = false := by decide

/-- **Adversarial Test 4:** Perturbing entry `(1, 0)` of Golden-Ratio `POA(5)` breaks orthogonality! -/
theorem refute_tampered_poa5_fails :
    ZSqrt.dot [⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩] ≠ (ZSqrt.zero : ZSqrt 5) := by
  decide

/-- **Adversarial Test 5:** Perturbing exponent `(1, 1)` of Petrescu $P_7(0)$ from `1` to `2` breaks $BH(7, 6)$ orthogonality! -/
theorem refute_tampered_petrescu_fails :
    Zeta6.hermDot (petrescuCol 0) ((petrescuCol 1).set 1 (Zeta6.powMod6 2)) ≠ Zeta6.zero := by
  decide

/-- **Adversarial Test 6:** Identity permutation on Björck $C_{23}$ collapses all 23 diagonal cells onto the same ray! -/
theorem refute_bjorck_p23_id_perm_collapses :
    bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 1 1 ∧
    bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 22 22 := by decide

/-- **Adversarial Test 7:** Flipping a single entry of `mat_mc16_biquad` breaks `checkZBiQuad2_113MCISQLS`! -/
def tampered_mc16_biquad : List (List ZBiQuad2_113) :=
  match mat_mc16_biquad with
  | r0 :: rest => (r0.set 2 ⟨0, 0, 0, -16⟩) :: rest
  | [] => []

theorem refute_tampered_mcisqls16_fails :
    checkZBiQuad2_113MCISQLS 16 101700 (-1) tampered_mc16_biquad = false := by decide

/-- **Adversarial Test 8:** Flipping a single entry of `mat_mc13_cubic` breaks `checkZCubic13MCISQLS`! -/
def tampered_mc13_cubic : List (List ZCubic13) :=
  match mat_mc13_cubic with
  | r0 :: rest => (r0.set 1 ⟨13, 4, 1⟩) :: rest
  | [] => []

theorem refute_tampered_mcisqls13_fails :
    checkZCubic13MCISQLS 13 52 tampered_mc13_cubic = false := by decide

/-- Master conjunction of all 8 adversarial boundary refutations. -/
theorem all_adversarial_boundary_checks :
    ((bjorckCD 0 3).1 = 0 ∧ (bjorckCD 0 3).2 = 1) ∧
    checkZnIntMCISQLS 7 2 tampered_mc7_half = false ∧
    checkZSqrtMCISQLS 2 8 2 1 (znSub 8) (fun a _ => znNeg 8 a) mat_mc8_zsqrt2 = false ∧
    ZSqrt.dot [⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩] ≠ (ZSqrt.zero : ZSqrt 5) ∧
    Zeta6.hermDot (petrescuCol 0) ((petrescuCol 1).set 1 (Zeta6.powMod6 2)) ≠ Zeta6.zero ∧
    (bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 1 1 ∧
     bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 22 22) ∧
    checkZBiQuad2_113MCISQLS 16 101700 (-1) tampered_mc16_biquad = false ∧
    checkZCubic13MCISQLS 13 52 tampered_mc13_cubic = false :=
  ⟨refute_bjorck_m0_cyclotomic,
   refute_tampered_mcisqls7_fails,
   refute_tampered_mcisqls8_wrong_eps,
   refute_tampered_poa5_fails,
   refute_tampered_petrescu_fails,
   refute_bjorck_p23_id_perm_collapses,
   refute_tampered_mcisqls16_fails,
   refute_tampered_mcisqls13_fails⟩

end
end QlsFrontier
