/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# Gaussian transverse density and an exponential axial tail

The integrals do not involve the Dirac equation. We will bound
the normalization and second moment of a smooth exact wave by
these elementary integrals.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {b : ℝ}

/-- A unit transverse Gaussian, integrated without normalization. -/
theorem gaussian_cross_section (f : ℝ → ℝ) :
    (∫ x : Space, exp (-(x 0^2 + x 1^2)) * f (x 2)) = π * (∫ z, f z) := by
  let g (t : ℝ) := exp (-1 * t^2)
  let v : Fin 3 → ℝ → ℝ := ![g, g, f]
  have h (x : Space) : exp (-(x 0^2 + x 1^2)) * f (x 2) = ∏ i, v i (x i) := by
    rw [Fin.prod_univ_three]
    change _ = g (x 0) * g (x 1) * f (x 2)
    rw [show -(x 0^2 + x 1^2) = -1 * x 0^2 + -1 * x 1^2 by ring, exp_add]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) v, Fin.prod_univ_three]
  change (∫ x, g x) * (∫ x, g x) * (∫ x, f x) = _
  have v₁ : (∫ t, g t) = √π := (integral_gaussian 1).trans (by rw [div_one])
  rw [v₁, Real.mul_self_sqrt pi_pos.le]

private theorem axis_moments (n : ℕ) :
    (∫ x : ℝ, |x| ^ n * exp (-|x|)) = 2 * (n.factorial : ℝ) := by
  have i := integral_rpow_mul_exp_neg_rpow (p := 1) (q := (n:ℝ)) one_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [integral_comp_abs (f := fun x => x^n * exp (-x))]
  simpa [Gamma_nat_eq_factorial] using i

/-- A comparison profile with exact zeroth and second moments. -/
def laplaceCylinder (x : Space) : ℝ := exp (-(x 0^2 + x 1^2)) * exp (-|x 2|)

theorem laplace_cylinder_moments :
    (∫ x, laplaceCylinder x) = 2 * π ∧
    (∫ x, x 2 ^ 2 * laplaceCylinder x) = 4 * π := by
  have a : (∫ z : ℝ, exp (-|z|)) = 2 := by simpa using axis_moments 0
  have b : (∫ z : ℝ, z^2 * exp (-|z|)) = 4 := by
    have h := axis_moments 2
    norm_num [Nat.factorial] at h
    exact h
  constructor
  · unfold laplaceCylinder
    rw [gaussian_cross_section (fun z => exp (-|z|)), a]
    ring
  have h (x : Space) : x 2 ^ 2 * laplaceCylinder x =
      exp (-(x 0^2 + x 1^2)) * (x 2 ^ 2 * exp (-|x 2|)) := mul_left_comm _ _ _
  simp_rw [h]
  rw [gaussian_cross_section (fun z => z^2 * exp (-|z|)), b]
  ring

theorem laplace_cylinder_values :
    laplaceCylinder 0 = 1 ∧ laplaceCylinder ![0, 0, 1] < 1 := by
  simp [laplaceCylinder]

end Zitter.SelfField
