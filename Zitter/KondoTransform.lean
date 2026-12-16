/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Removing the extra singular point of the linearized mass equation

Kondo and Nakatani, Prog. Theor. Phys. 88 (1992), p. 743, Eqs. (3.12)--(3.14).
Use x for their inverse coupling variable and c for their 9/(4N).
The forward map uses the mass and its derivative, and the inverse
uses the integrated variable and its derivative. These local identities
apply on every interval in x > 0 avoiding 1.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {x c : ℝ} {U V B D : ℝ → ℝ}

/-- Integrated variable recovered from the derivative of the mass. -/
def kondoFlux (c : ℝ) (D : ℝ → ℝ) (x : ℝ) := x ^ 2 * D x / (c * (x - 1))

/-- Mass derivative recovered from the integrated variable. -/
def kondoSlope (c : ℝ) (U : ℝ → ℝ) (x : ℝ) := c * (x - 1) * U x / x ^ 2

theorem kondo_inverse (hx : 0 < x) (he : x ≠ 1) (hc : 0 < c) :
    kondoFlux c (kondoSlope c U) x = U x ∧ kondoSlope c (kondoFlux c D) x = D x := by
  have hh := sub_ne_zero.mpr he
  unfold kondoFlux kondoSlope
  constructor <;> field_simp

/-- From the linearized equation (3.12) for mass B to
U'' - U' + c(x-1)U/x² = 0 with U' = U - B. -/
theorem kondo_to_moment (hx : 0 < x) (he : x ≠ 1) (hc : 0 < c)
    (db : HasDerivAt B (D x) x)
    (dd : HasDerivAt D ((x / (x - 1) - 2 / x) * D x - c * (1 / x - 1 / x ^ 2) * B x) x) :
    let F := kondoFlux c D
    HasDerivAt F (F x - B x) x ∧
    HasDerivAt (fun t => F t - B t) (F x - B x - kondoSlope c F x) x := by
  intro F
  have hd := sub_ne_zero.mpr he
  have h1 := hasDerivAt_id' x
  have h2 := (h1.sub_const 1).const_mul c
  have hf : HasDerivAt F (F x - B x) x := by
    refine (((h1.fun_pow 2).fun_mul dd).fun_div h2 (mul_ne_zero hc.ne' hd)).congr_deriv ?_
    unfold F kondoFlux
    norm_num
    field_simp
    ring
  exact ⟨hf, (hf.sub db).congr_deriv (by rw [(kondo_inverse (U := F) hx he hc).2])⟩

/-- In the reverse direction the mass B = U - U' satisfies (3.12).
Its first derivative formula survives at x = 1. -/
theorem moment_to_kondo (hx : 0 < x) (du : HasDerivAt U (V x) x)
    (dv : HasDerivAt V (V x - kondoSlope c U x) x) :
    let D := kondoSlope c U
    HasDerivAt (fun t => U t - V t) (D x) x ∧
    (x ≠ 1 → HasDerivAt D
      ((x / (x - 1) - 2 / x) * D x - c * (1 / x - 1 / x ^ 2) * (U x - V x)) x) := by
  intro D
  refine ⟨(du.sub dv).congr_deriv (by unfold D; ring), ?_⟩
  intro he
  have hd := sub_ne_zero.mpr he
  have h1 := hasDerivAt_id' x
  have h2 := (h1.sub_const 1).const_mul c
  refine ((h2.fun_mul du).fun_div (h1.fun_pow 2) (sq_pos_of_pos hx).ne').congr_deriv ?_
  unfold D kondoSlope
  norm_num
  field_simp
  ring

/-- Both boundary conditions of (3.13) in the integrated variable.
Use the first equivalence at the ultraviolet end, the second at the
finite infrared end. -/
theorem kondo_boundaries (hx : 0 < x) (he : x ≠ 1) (hc : 0 < c) :
    (U x - V x + x / (1 - x) * kondoSlope c U x = 0 ↔
      (x - c) * U x - x * V x = 0) ∧
    (kondoSlope c U x = 0 ↔ U x = 0) := by
  have hd := sub_ne_zero.mpr he
  unfold kondoSlope
  constructor
  · rw [show 1 - x = -(x - 1) by ring]
    field_simp
    constructor <;> intro h <;> linarith
  · simp [mul_ne_zero hc.ne' hd, hx.ne']

end Zitter.MassScale
