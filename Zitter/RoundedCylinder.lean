/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LaplaceCylinder

/-!
# Rounding the axis without losing the width estimate

For the channel with 2m = 1 the number density is a smooth
Gaussian in the transverse directions times exp(−√(b²+z²)).
Compare it to the limiting two-sided exponential.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {b : ℝ}

/-- The unnormalized channel density at mass 1/2. -/
def roundedCylinder (b : ℝ) (x : Space) : ℝ :=
  exp (-(x 0^2 + x 1^2)) * exp (-√(b^2 + x 2^2))

theorem rounded_cylinder_examples :
    roundedCylinder 0 = laplaceCylinder ∧ roundedCylinder 1 0 < laplaceCylinder 0 := by
  constructor
  · funext x
    simp [roundedCylinder, laplaceCylinder, sqrt_sq_eq_abs]
  simp [roundedCylinder, laplaceCylinder]

theorem rounded_cylinder_sandwich (hb : 0 < b) (x : Space) :
    exp (-b) * laplaceCylinder x ≤ roundedCylinder b x ∧
      roundedCylinder b x ≤ laplaceCylinder x := by
  have lo : |x 2| ≤ √(b^2 + x 2^2) := by
    rw [le_sqrt (by positivity) (by positivity), sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hi : √(b^2 + x 2^2) ≤ b + |x 2| := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs (x 2), mul_nonneg hb.le (abs_nonneg (x 2))]⟩
  unfold roundedCylinder laplaceCylinder
  rw [mul_left_comm (exp (-b)), ← exp_add]
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le⟩

theorem rounded_cylinder_integrable (hb : 0 < b) :
    Integrable (roundedCylinder b) ∧ Integrable (fun x => x 2 ^ 2 * roundedCylinder b x) := by
  obtain ⟨a, m⟩ := laplace_cylinder_moments
  have i := Integrable.of_integral_ne_zero (a.trans_ne (by positivity))
  have j := Integrable.of_integral_ne_zero (m.trans_ne (by positivity))
  have c : Continuous (roundedCylinder b) := by unfold roundedCylinder; fun_prop
  have pos (x) : 0 ≤ roundedCylinder b x := by unfold roundedCylinder; positivity
  constructor
  · apply i.mono' c.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (pos _)]
    exact (rounded_cylinder_sandwich hb x).2
  apply j.mono' (((continuous_apply 2).pow 2).mul c).aestronglyMeasurable
  filter_upwards with x
  change ‖x 2 ^ 2 * roundedCylinder b x‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pos _))]
  exact mul_le_mul_of_nonneg_left (rounded_cylinder_sandwich hb x).2 (sq_nonneg _)

theorem rounded_cylinder_bounds (hb : 0 < b) :
    0 < (∫ x, roundedCylinder b x) ∧
      (∫ x, x 2 ^ 2 * roundedCylinder b x) ≤ 2 * exp b * (∫ x, roundedCylinder b x) := by
  obtain ⟨a, m⟩ := laplace_cylinder_moments
  have i := Integrable.of_integral_ne_zero (a.trans_ne (by positivity))
  have j := Integrable.of_integral_ne_zero (m.trans_ne (by positivity))
  obtain ⟨p, q⟩ := rounded_cylinder_integrable hb
  have lo := integral_mono (i.const_mul (exp (-b))) p (fun x =>
    (rounded_cylinder_sandwich hb x).1)
  have hi := integral_mono q j (fun x =>
    mul_le_mul_of_nonneg_left (rounded_cylinder_sandwich hb x).2 (sq_nonneg _))
  rw [integral_const_mul, a] at lo
  rw [m] at hi
  refine ⟨lt_of_lt_of_le (by positivity) lo, hi.trans ?_⟩
  have z := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2 * exp b by positivity)
  rw [exp_neg] at z
  have h : 2 * exp b * ((exp b)⁻¹ * (2*π)) = 4*π := by field_simp; ring
  rwa [h] at z

end Zitter.SelfField
