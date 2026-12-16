/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundedCylinder

/-!
# A Gaussian perpendicular to a spin axis

For the zero axial projection endpoint we instead align the wave
along the x axis. The transverse Gaussian in z can be squeezed
independently of its longitudinal confinement.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {b : ℝ}

/-- The second moment of exp(-b z²) is 1/(2b) times its integral. -/
theorem transverse_gaussian_width (hb : 0 < b) :
    (∫ z : ℝ, z ^ 2 * exp (-b * z ^ 2)) = (1 / (2 * b)) * (∫ z : ℝ, exp (-b * z ^ 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
  have j := integral_exp_neg_mul_rpow (p := 2) two_pos hb
  rw [show -((2:ℝ) + 1) / 2 = -1 / 2 + -1 by norm_num, Real.rpow_add hb, Real.rpow_neg_one,
    show ((2:ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num] at h
  simp only [Real.rpow_two] at h j
  have e := integral_comp_abs (f := fun z => z ^ 2 * exp (-b * z ^ 2))
  have f := integral_comp_abs (f := fun z => exp (-b * z ^ 2))
  simp only [sq_abs] at e f
  rw [e, f, h, j]
  ring

theorem transverse_integrals (b : ℝ) (f : ℝ → ℝ) :
    (∫ y : Space, exp (-√(1 + y 0 ^ 2)) * exp (-b * y 1 ^ 2) * f (y 2)) =
      (∫ z : ℝ, exp (-√(1 + z ^ 2))) * √(π / b) * ∫ z, f z := by
  let a (t : ℝ) := exp (-√(1 + t ^ 2))
  let g (t : ℝ) := exp (-b * t ^ 2)
  let v : Fin 3 → ℝ → ℝ := ![a,g,f]
  have h (y : Space) : exp (-√(1 + y 0 ^ 2)) * exp (-b * y 1 ^ 2) * f (y 2) =
      ∏ i, v i (y i) := by rw [Fin.prod_univ_three]; rfl
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) v, Fin.prod_univ_three]
  change (∫ z, a z) * (∫ z, g z) * (∫ z, f z) = _
  rw [show (∫ z, g z) = √(π / b) from integral_gaussian b]

theorem polar_axis_positive : 0 < ∫ z : ℝ, exp (-√(1 + z ^ 2)) := by
  have p := (rounded_cylinder_bounds one_pos).1
  have eq : roundedCylinder 1 =
      fun x => exp (-(x 0 ^ 2 + x 1 ^ 2)) * exp (-√(1 + x 2 ^ 2)) := by
    funext x
    simp [roundedCylinder]
  rw [eq, gaussian_cross_section (fun z => exp (-√(1 + z ^ 2)))] at p
  exact pos_of_mul_pos_right p pi_pos.le

end Zitter.SelfField
