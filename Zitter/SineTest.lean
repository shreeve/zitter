/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Bounded Fourier tests for a divergence

There are no spatial moment assumptions. A sine test against the
divergence reads a cosine coefficient of one component of the flux.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {F : Fin 3 → Space → ℝ} {g f : Space → ℝ}

private theorem pd_sine (k : ℝ) (i j : Fin 3) (x : Space) :
    pd (fun y => Real.sin (k * y i)) j x =
      if j = i then k * Real.cos (k*x i) else 0 := by
  have h := ((hasFDerivAt_apply i x (𝕜 := ℝ)).const_mul k).sin
  unfold pd
  erw [h.fderiv]
  by_cases e : j = i
  · simp [e, mul_comm]
  simp [e, Ne.symm e]

theorem bounded_weight_integrable (hf : Integrable f) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ 1) : Integrable (fun x => g x * f x) := by
  apply hf.norm.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

theorem cosine_integral_continuous (hf : Integrable f) (j : Fin 3) :
    Continuous (fun k : ℝ => ∫ x, Real.cos (k*x j) * f x) := by
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
    (fun k => (Real.continuous_cos.comp (continuous_const.mul
      (continuous_apply j))).aestronglyMeasurable.mul hf.aestronglyMeasurable) _ hf.norm
  · filter_upwards with x
    fun_prop
  intro k
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Weak derivative identity valid for an integrable divergence,
including zero frequency. -/
theorem sine_divergence (hf : ∀ i, ContDiff ℝ 1 (F i)) (hi : ∀ i, Integrable (F i))
    (hg : Integrable g) (div : ∀ x, ∑ i, pd (F i) i x = g x) (j : Fin 3) (k : ℝ) :
    (∫ x, Real.sin (k*x j) * g x) + k * (∫ x, Real.cos (k*x j) * F j x) = 0 := by
  let w (x : Space) := Real.sin (k * x j)
  have d : ContDiff ℝ 1 w := by unfold w; fun_prop
  have u (i) : Integrable (fun x => w x * F i x) :=
    bounded_weight_integrable (hi i) d.continuous (fun _ => Real.abs_sin_le_one _)
  have v : Integrable (fun x => w x * g x) :=
    bounded_weight_integrable hg d.continuous (fun _ => Real.abs_sin_le_one _)
  have b : Integrable (fun x => Real.cos (k*x j) * F j x) :=
    bounded_weight_integrable (hi j) (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  rw [← integral_const_mul, ← integral_add v (b.const_mul k)]
  apply spatial_divergence_zero (fun i => d.mul (hf i)) u (v.add (b.const_mul k))
  intro x
  simp only [pd_product (d.differentiable one_ne_zero) ((hf _).differentiable one_ne_zero),
    Finset.sum_add_distrib, ← Finset.mul_sum, div]
  simp [w, pd_sine, mul_ite, mul_comm, mul_left_comm]

private theorem sinc_continuous (hf : Integrable f) (j : Fin 3) :
    Continuous (fun k : ℝ => ∫ x, Real.sinc (k*x j) * f x) := by
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
    (fun k => (Real.continuous_sinc.comp (continuous_const.mul
      (continuous_apply j))).aestronglyMeasurable.mul hf.aestronglyMeasurable) _ hf.norm
  · filter_upwards with x
    fun_prop
  intro k
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)

/-- The flux itself needs no moment. It suffices that the signed
source has one integrable coordinate moment. -/
theorem divergence_moment (hf : ∀ i, ContDiff ℝ 1 (F i)) (hi : ∀ i, Integrable (F i))
    (hg : Integrable g) (div : ∀ x, ∑ i, pd (F i) i x = g x) (j : Fin 3)
    (hm : Integrable (fun x => x j * g x)) :
    (∫ x, x j * g x) + (∫ x, F j x) = 0 := by
  let B (k : ℝ) := (∫ x, Real.sinc (k*x j) * (x j * g x)) +
    (∫ x, Real.cos (k*x j) * F j x)
  have c : Continuous B := (sinc_continuous hm j).add (cosine_integral_continuous (hi j) j)
  have bal (k : ℝ) (hk : k ≠ 0) : B k = 0 := by
    have e (x : Space) :
        k * (Real.sinc (k*x j) * (x j * g x)) = Real.sin (k*x j) * g x := by
      by_cases h : x j = 0
      · simp [h]
      rw [Real.sinc_of_ne_zero (mul_ne_zero hk h)]
      field_simp
    apply (mul_eq_zero.mp (show k * B k = 0 from ?_)).resolve_left hk
    unfold B
    rw [mul_add, ← integral_const_mul]
    simp_rw [e]
    exact sine_divergence hf hi hg div j k
  have h : B =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact bal k hk
  have z := tendsto_nhds_unique ((c.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' h.symm)
  simpa [B] using z

end Zitter.SelfField
