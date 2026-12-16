/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialMoment

/-!
# Removing the radius from the self-field correction

Two different position factors appear in the magnetic moment identity.
Swap the source and observation points in the vector term. The difference
of positions cancels the distance in the Coulomb kernel. The remaining
direction is antisymmetric, so only velocity differences contribute.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private def turn (x : Space) : Space := WithLp.toLp 2 ![-x 1, x 0, 0]

private theorem turn_inner (x y : Space) : ⟪turn x, y⟫ = crossZ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, turn, crossZ]
  ring

private def arm (z : Space × Space) : Space := ‖z.1 - z.2‖⁻¹ • turn (z.1 - z.2)

private theorem arm_swap (z : Space × Space) : arm z.swap = -arm z := by
  have h : turn (z.2 - z.1) = -turn (z.1 - z.2) := by
    ext i
    fin_cases i <;> simp [turn]
  simp only [arm, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1, h, smul_neg]

private theorem arm_bound (z : Space × Space) : ‖arm z‖ ≤ 1 := by
  have h (x : Space) : ‖turn x‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change (-x 1)^2 + x 0^2 + (0:ℝ)^2 ≤ x 0^2 + x 1^2 + x 2^2
    nlinarith [sq_nonneg (x 2)]
  rw [arm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h _) (by positivity : 0 ≤ ‖z.1 - z.2‖⁻¹)).trans ?_
  by_cases e : z.1 - z.2 = 0
  · simp [e]
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]

private theorem difference (j : Space → Space) (z : Space × Space) :
    ‖z.1 - z.2‖⁻¹ * crossZ z.1 (j z.1) - ‖z.2 - z.1‖⁻¹ * crossZ z.2 (j z.1) =
      ⟪arm z, j z.1⟫ := by
  rw [arm, real_inner_smul_left, turn_inner, norm_sub_rev z.2 z.1]
  simp only [crossZ, PiLp.sub_apply]
  ring

/-- The correction D in ωM = J + s/2 + gD satisfies 2D² ≤ mean squared
speed. Both the electric and magnetic potentials must come from the same
current and the same kernel. The measure μ contains the density, so j is
the local current divided by the density. -/
theorem moment_cancellation (μ : Measure Space) [IsProbabilityMeasure μ]
    (φ : Space → ℝ) (a j : Space → Space)
    (hj : Integrable j μ) (hs : Integrable (fun x => ‖j x‖ ^ 2) μ)
    (ha : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖⁻¹ • j y) μ)
    (he : Integrable (fun z => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (j z.1)) (μ.prod μ))
    (hb : Integrable (fun z => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (j z.2)) (μ.prod μ))
    (electric : ∀ᵐ x ∂μ, φ x = ∫ y, ‖x - y‖⁻¹ ∂μ)
    (magnetic : ∀ᵐ x ∂μ, a x = ∫ y, ‖x - y‖⁻¹ • j y ∂μ) :
    2 * (∫ x, φ x * crossZ x (j x) - crossZ x (a x) ∂μ)^2 ≤ ∫ x, ‖j x‖ ^ 2 ∂μ := by
  let f := fun z : Space × Space => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (j z.1)
  let b := fun z : Space × Space => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (j z.2)
  have h : (∫ x, φ x * crossZ x (j x) - crossZ x (a x) ∂μ) =
      ∫ z, f z - b z ∂μ.prod μ := by
    erw [integral_prod _ (he.sub hb)]
    refine integral_congr_ae ?_
    filter_upwards [electric, magnetic, ha, he.prod_right_ae, hb.prod_right_ae] with x e m i l r
    change φ x * crossZ x (j x) - crossZ x (a x) = ∫ y, f (x,y) - b (x,y) ∂μ
    rw [integral_sub l r, e, m, ← integral_mul_const, ← turn_inner x (∫ y, _ ∂μ),
      ← integral_inner i]
    simp only [real_inner_smul_right, turn_inner]
  have d : (fun z => f z - b z.swap) = (fun z => ⟪arm z, j z.1⟫) := funext (difference j)
  have i : Integrable (fun z => ⟪arm z, j z.1⟫) (μ.prod μ) := by
    rw [← d]
    exact he.sub hb.swap
  have eq : (∫ z, f z - b z ∂μ.prod μ) = ∫ z, ⟪arm z, j z.1⟫ ∂μ.prod μ := by
    rw [← d]
    erw [integral_sub he hb, integral_sub he hb.swap]
    exact congrArg ((∫ z, f z ∂μ.prod μ) - ·) (integral_prod_swap b).symm
  rw [h, eq]
  exact (antisymmetric_bound μ j arm hj hs arm_bound arm_swap i).trans
    (sub_le_self _ (sq_nonneg _))

end Zitter.SelfField
