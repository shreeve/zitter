/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StressEnvelope

/-!
# Compact scalar tests and a divergence with integrable total

A spatial current and its divergence need only be integrable.
No condition on the separate diagonal derivatives is needed at infinity.
The compact tests apply to both Gauss and charge continuity equations.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

variable {F : Fin 3 → Space → ℝ} {g χ : Space → ℝ}

private theorem test_integrable (hc : HasCompactSupport χ) (hχ : Continuous χ)
    (hg : Continuous g) : Integrable (fun x => χ x * g x) :=
  (hχ.mul hg).integrable_of_hasCompactSupport hc.mul_right

/-- Integration by parts against a compact C¹ scalar test. -/
theorem test_divergence (hf : ∀ k, ContDiff ℝ 1 (F k))
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (div : ∀ x, ∑ k, pd (F k) k x = g x) :
    (∫ x, χ x * g x) = -∑ k, ∫ x, pd χ k x * F k x := by
  have h₁ (k) := test_integrable hc hχ.continuous (continuous_pd (hf k) k)
  have h₂ (k) := test_integrable (hasCompactSupport_pd hc k)
    (continuous_pd hχ k) (hf k).continuous
  have h (k) : (∫ x, χ x * pd (F k) k x) = -∫ x, pd χ k x * F k x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := χ) (g := F k)
      (v := Pi.single k 1) (h₂ k) (h₁ k) (test_integrable hc hχ.continuous (hf k).continuous)
      (fun x _ => hχ.differentiable one_ne_zero x)
      (fun x _ => (hf k).differentiable one_ne_zero x)
  simp_rw [← div, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => h₁ k)]
  simp_rw [h, Finset.sum_neg_distrib]

theorem scaled_pd (hχ : ContDiff ℝ 1 χ) (a : ℝ) (y x : Space) (k : Fin 3) :
    pd (fun t => χ (a • (t - y))) k x = a * pd χ k (a • (x - y)) := by
  have dh := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul a
  have h := ((hχ.differentiable one_ne_zero) (a • (x - y))).hasFDerivAt.comp x dh
  unfold pd
  erw [h.fderiv]
  simp

/-- An expanding bump recovers the entire integral, even for signed
integrands. The limit is in the inverse radius. -/
theorem bump_limit (χ : ContDiffBump (0 : Space)) (hg : Integrable g) :
    Tendsto (fun r : ℝ => ∫ x, χ (r • x) * g x) (𝓝 0) (𝓝 (∫ x, g x)) := by
  have one : χ 0 = 1 := χ.one_of_mem_closedBall (by simpa using χ.rIn_pos.le)
  have c (r : ℝ) : Continuous (fun x : Space => χ (r • x)) :=
    χ.continuous.comp (by fun_prop : Continuous (fun x : Space => r • x))
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r : ℝ => fun x => χ (r • x) * g x) (fun x => ‖g x‖)
    (Eventually.of_forall fun r => (c r).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ?_ hg.norm ?_
  · filter_upwards with r
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ χ (r • x) from χ.nonneg)]
    exact χ.le_one
  · filter_upwards with x
    have h : Continuous (fun r : ℝ => χ (r • x) * g x) :=
      (χ.continuous.comp (continuous_id.smul continuous_const)).mul continuous_const
    simpa only [zero_smul, one, one_mul] using h.continuousAt.tendsto (x := 0)

/-- Compactly tested divergence tends to zero for any integrable flux.
The divergence itself need not be absolutely integrable. -/
theorem tested_divergence_limit (hf : ∀ k, ContDiff ℝ 1 (F k))
    (hi : ∀ k, Integrable (F k)) (div : ∀ x, ∑ k, pd (F k) k x = g x)
    (χ : ContDiffBump (0 : Space)) :
    Tendsto (fun n : ℕ => ∫ x, χ ((n + 1 : ℝ)⁻¹ • x) * g x) atTop (𝓝 0) := by
  let a := fun n : ℕ => (n + 1 : ℝ)⁻¹
  have ha (n) : 0 < a n := by unfold a; positivity
  have az : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let f := fun n (x : Space) => χ (a n • x)
  have cf (n) : ContDiff ℝ 1 (f n) :=
    χ.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => a n • x))
  have grad (n : ℕ) (k : Fin 3) (x : Space) :
      pd (f n) k x = a n * pd χ k (a n • x) := by
    simpa only [sub_zero] using scaled_pd χ.contDiff (a n) 0 x k
  have piece (k : Fin 3) :
      Tendsto (fun n => ∫ x, pd (f n) k x * F k x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := (hasCompactSupport_pd χ.hasCompactSupport k).exists_bound_of_continuous
      (continuous_pd χ.contDiff k)
    let U (n) (x : Space) := pd χ k (a n • x) * F k x
    have hu : Tendsto (fun n => ∫ x, U n x) atTop (𝓝 (∫ x, pd χ k 0 * F k x)) := by
      apply tendsto_integral_of_dominated_convergence (F := U) (fun x => C * ‖F k x‖)
      · intro n
        have h : Continuous (fun x : Space => a n • x) := by fun_prop
        have hU : Continuous (U n) :=
          ((continuous_pd χ.contDiff k).comp h).mul (hf k).continuous
        exact hU.aestronglyMeasurable
      · exact (hi k).norm.const_mul _
      · intro n
        filter_upwards with x
        unfold U
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
      · filter_upwards with x
        have hx : Tendsto (fun n => a n • x) atTop (𝓝 0) := by simpa using az.smul_const x
        exact ((continuous_pd χ.contDiff k).continuousAt.tendsto.comp hx).mul_const (F k x)
    have ht := az.mul hu
    rw [zero_mul] at ht
    simp only [grad, mul_assoc, integral_const_mul]
    exact ht
  have rhs := tendsto_finsetSum Finset.univ (fun k _ => piece k)
  simp only [Finset.sum_const_zero] at rhs
  have h := rhs.neg
  rw [neg_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (test_divergence hf (cf n) (χ.hasCompactSupport.comp_smul (ha n).ne') div).symm

/-- An integrable flux with integrable divergence has zero total
divergence. Use expanding cutoffs and integrate by parts before taking
the limit, so only the sum of the three derivatives needs control. -/
theorem spatial_divergence_zero (hf : ∀ k, ContDiff ℝ 1 (F k))
    (hi : ∀ k, Integrable (F k)) (hg : Integrable g)
    (div : ∀ x, ∑ k, pd (F k) k x = g x) : (∫ x, g x) = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  have az : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_nhds_unique ((bump_limit χ hg).comp az) (tested_divergence_limit hf hi div χ)

/-- A one-sided divergence of an integrable flux vanishes pointwise.
Compare with any compactly localized portion of that divergence. -/
theorem nonnegative_divergence_zero (hf : ∀ k, ContDiff ℝ 1 (F k))
    (hi : ∀ k, Integrable (F k)) (div : ∀ x, ∑ k, pd (F k) k x = g x)
    (hn : ∀ x, 0 ≤ g x) (u : Space) : g u = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1,2,one_pos,one_lt_two⟩
  let b : ContDiffBump u := ⟨1,2,one_pos,one_lt_two⟩
  have cg : Continuous g := by
    rw [← funext div]
    exact continuous_finsetSum _ fun k _ => continuous_pd (hf k) k
  have ci : Integrable (fun x => b x * g x) :=
    (b.continuous.mul cg).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  have az : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have e : (∫ x, b x * g x) ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((bump_limit χ ci).comp az)
      (tested_divergence_limit hf hi div χ)
    filter_upwards with n
    have h := χ.hasCompactSupport.comp_smul (by positivity : (n + 1 : ℝ)⁻¹ ≠ 0)
    have c : Continuous (fun x : Space => χ ((n + 1 : ℝ)⁻¹ • x)) :=
      χ.continuous.comp (continuous_const_smul _)
    exact integral_mono ((c.mul (b.continuous.mul cg)).integrable_of_hasCompactSupport h.mul_right)
      ((c.mul cg).integrable_of_hasCompactSupport h.mul_right)
      (fun x => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hn x) b.le_one) χ.nonneg)
  by_contra h
  exact e.not_gt (integral_pos_of_integrable_nonneg_ne_zero (x := u) (b.continuous.mul cg) ci
    (fun y => mul_nonneg b.nonneg (hn y)) (by simpa [b.eventuallyEq_one.eq_of_nhds] using h))

end Zitter.SelfField
