/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLinear

/-!
# An exact ultraviolet test for the finite linear problem

The determinant between any supplied solution and the explicit
infrared solution vanishes on the whole interval. This gives a necessary
and sufficient condition at the trial ultraviolet boundary.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {l r : ℝ} {B D : ℝ → ℝ}

private theorem linear_test_det (hl : 4.5 ≤ l) (hr : l < r)
    (hb : ∀ w ∈ Icc l r, HasDerivAt B (D w) w ∧
      HasDerivAt D ((w / (w - 1) - 2 / w) * D w - 2.25 * (1 / w - 1 / w ^ 2) * B w) w)
    (hir : D r = 0) :
    linearMass r l * kondoFlux 2.25 D l = linearMoment r l * B l := by
  let A := kondoFlux 2.25 D
  let X := fun w => linearMass r w * A w - linearMoment r w * B w
  let Y := fun w => exp (-w) * X w
  have hy (w : ℝ) (hw : w ∈ Icc l r) : HasDerivAt Y 0 w := by
    have he := hl.trans hw.1
    have hp : 0 < w := by linarith
    have hn : w ≠ 1 := by linarith
    obtain ⟨hm, hd⟩ := hb w hw
    have ha : HasDerivAt A (A w - B w) w :=
      (kondo_to_moment hp hn (by norm_num : (0:ℝ) < 2.25) hm hd).1
    have hf : HasDerivAt B (kondoSlope 2.25 A w) w := by
      unfold A
      rw [(kondo_inverse (U := A) hp hn (by norm_num : (0:ℝ) < 2.25)).2]
      exact hm
    have hx : HasDerivAt X (X w) w := by
      refine (((linear_mass_deriv he).fun_mul ha).sub
        ((linear_moment_deriv he).fun_mul hf)).congr_deriv ?_
      unfold X kondoSlope
      ring
    refine ((hasDerivAt_id' w).neg.exp.fun_mul hx).congr_deriv ?_
    ring
  obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope Y (fun _ => 0) hr
    (fun w hw => (hy w hw).continuousAt.continuousWithinAt)
    (fun w hw => hy w (Ioo_subset_Icc_self hw))
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hr.ne'))
  have hz : Y r = 0 := by
    simp [Y, X, A, kondoFlux, hir, (linear_ir (hl.trans hr.le)).1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hh.symm.trans hz)).resolve_left (exp_pos _).ne')

/-- Equivalence with a positive solution of the one-species linearized
mass equation, with zero bare source and finite infrared Neumann data.
The derivatives are on a neighborhood at the two regular endpoints. -/
theorem linear_test (hl : 4.5 ≤ l) (hr : l < r) :
    linearSource r l = 0 ↔
      ∃ B D : ℝ → ℝ, (∀ w ∈ Icc l r, 0 < B w ∧ HasDerivAt B (D w) w ∧
        HasDerivAt D ((w / (w - 1) - 2 / w) * D w - 2.25 * (1 / w - 1 / w ^ 2) * B w) w) ∧
        D r = 0 ∧ B l + l / (1 - l) * D l = 0 := by
  have hp : 0 < l := by linarith
  have hn : 1 - l ≠ 0 := by linarith
  have hk : l - 1 ≠ 0 := by linarith
  constructor
  · intro hz
    refine ⟨linearMass r, kondoSlope 2.25 (linearMoment r), fun w hw =>
      ⟨linear_mass_pos (hl.trans hw.1) hw.2, linear_kondo r (hl.trans hw.1)⟩, ?_, ?_⟩
    · simp [kondoSlope, (linear_ir (hl.trans hr.le)).1]
    · rw [← hz]
      unfold linearSource kondoSlope
      rw [show 1 - l = -(l - 1) by ring]
      field_simp
      ring
  · rintro ⟨B, D, hb, hir, huv⟩
    have hh := linear_test_det hl hr (fun w hw => (hb w hw).2) hir
    have hb0 := (hb l (left_mem_Icc.mpr hr.le)).1
    have hu : 2.25 / l * kondoFlux 2.25 D l = B l := by
      rw [show B l = -(l / (1 - l) * D l) by linarith, show 1 - l = -(l - 1) by ring]
      unfold kondoFlux
      field_simp
    apply (mul_eq_zero.mp (show linearSource r l * B l = 0 from ?_)).resolve_right hb0.ne'
    unfold linearSource
    linear_combination -(linearMass r l) * hu + (2.25 / l) * hh

end Zitter.MassScale
