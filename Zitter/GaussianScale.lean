/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussianPair

/-!
# Differentiating a Gaussian average by inverse length

With a the inverse length, differentiating a³ exp(−a² |x|²)
gives minus half the spatial Laplacian of exp(−a² |x|²).
All derivatives land on the test, so bounded continuity of
the observed field suffices.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}

/-- Gaussian integral at positive inverse length a. The constant
normalization factor is independent of a and left in the result. -/
def gaussianIntegral (f : Space → ℝ) (a : ℝ) :=
  ∫ z, (a ^ 3 * spatialGaussian (a ^ 2) z) * f z

theorem gaussianIntegral_scale (f : Space → ℝ) (ha : 0 < a) :
    gaussianIntegral f a = ∫ z, spatialGaussian 1 z * f (a⁻¹ • z) := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z => spatialGaussian 1 z * f (a⁻¹ • z)) a (hR := ha.le)
  simp only [spatialGaussian_scale,one_mul,inv_smul_smul₀ ha.ne',
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul] at h
  simp only [gaussianIntegral,mul_assoc,integral_const_mul,h]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

theorem gaussianIntegral_examples (ha : 0 < a) :
    gaussianIntegral (fun _ => 0) a = 0 ∧ 0 < gaussianIntegral (fun _ => 1) a := by
  simp only [gaussianIntegral_scale _ ha,mul_zero,mul_one,integral_zero]
  exact ⟨trivial,spatialGaussian_integral_pos one_pos⟩

private theorem gaussian_scale_derivative (a : ℝ) (z : Space) :
    HasDerivAt (fun s => s ^ 3 * spatialGaussian (s ^ 2) z)
      (-1/2 * spatialLaplacian (spatialGaussian (a ^ 2)) z) a := by
  have h := hasDerivAt_id' a
  rw [spatialGaussian_laplacian]
  unfold spatialGaussian
  convert (h.pow 3).mul (((h.pow 2).neg.mul_const (radius3 z ^ 2)).exp) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

private theorem gaussian_scale_bound (ha : 0 < a) (hs : s ∈ Icc (a / 2) (2 * a)) (z : Space) :
    ‖spatialLaplacian (spatialGaussian (s ^ 2)) z‖ ≤
      (4 * ((2*a) ^ 2) ^ 2 + 6 * (2*a) ^ 2) *
        ((1 + radius3 z ^ 2) * spatialGaussian ((a/2) ^ 2) z) := by
  have lo := pow_le_pow_left₀ (half_pos ha).le hs.1 2
  have up := pow_le_pow_left₀ ((half_pos ha).le.trans hs.1) hs.2 2
  have g : spatialGaussian (s ^ 2) z ≤ spatialGaussian ((a/2) ^ 2) z :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg lo) (sq_nonneg _))
  rw [spatialGaussian_laplacian,norm_mul,Real.norm_of_nonneg (spatialGaussian_pos _ _).le,
    ← mul_assoc,Real.norm_eq_abs]
  apply mul_le_mul _ g (spatialGaussian_pos _ _).le (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 4 * (s ^ 2) ^ 2 * radius3 z ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ 6 * s ^ 2)]
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) up 2)
    (sq_nonneg (radius3 z))
  nlinarith [mul_nonneg (sq_nonneg (2*a)) (sq_nonneg (radius3 z)),
    sq_nonneg ((2*a) ^ 2)]


/-- The derivative only involves the test. No derivative of f,
nor even a rate of decay of f, is required. -/
theorem gaussianIntegral_derivative (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ha : 0 < a) :
    HasDerivAt (gaussianIntegral f)
      (-1/2 * ∫ z, spatialLaplacian (spatialGaussian (a ^ 2)) z * f z) a := by
  let F (s : ℝ) (z : Space) := s ^ 3 * spatialGaussian (s ^ 2) z * f z
  let D (s : ℝ) (z : Space) :=
    -1/2 * (spatialLaplacian (spatialGaussian (s ^ 2)) z * f z)
  let U (z : Space) := (1 + radius3 z ^ 2) * spatialGaussian ((a/2) ^ 2) z
  let B := 4 * ((2*a) ^ 2) ^ 2 + 6 * (2*a) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have t : Icc (a / 2) (2 * a) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have c (s) : Continuous (F s) :=
    (continuous_const.mul (spatialGaussian_smooth _).continuous).mul hf
  have d : Continuous (D a) :=
    continuous_const.mul ((laplacian_continuous (spatialGaussian_smooth _)).mul hf)
  have i : Integrable (F a) :=
    ((spatialGaussian_integrable (pow_pos ha 2)).const_mul _).mul_bdd
      hf.aestronglyMeasurable (Eventually.of_forall hb)
  have u : Integrable U := gaussian_moment_integrable (by positivity)
  have b (z) (s) (hs : s ∈ Icc (a / 2) (2 * a)) :
      ‖D s z‖ ≤ ‖(-1/2:ℝ)‖ * ((B * U z) * C) := by
    unfold D
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul (gaussian_scale_bound ha hs z) (hb z) (norm_nonneg _)
      (mul_nonneg hB (mul_nonneg (by positivity) (spatialGaussian_pos _ _).le))
  have v (z) (s : ℝ) : HasDerivAt (fun s => F s z) (D s z) s := by
    unfold D
    rw [← mul_assoc]
    exact (gaussian_scale_derivative s z).mul_const _
  have r := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) t (Eventually.of_forall fun s => (c s).aestronglyMeasurable)
    i d.aestronglyMeasurable (Eventually.of_forall b)
    (((u.const_mul B).mul_const C).const_mul ‖(-1/2:ℝ)‖)
    (Eventually.of_forall fun z s _ => v z s)).2
  rw [← integral_const_mul]
  exact r

end Zitter.SelfField
