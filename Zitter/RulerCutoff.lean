/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RulerGradient

/-!
# Compact tests approximating the radial charge weight

Truncate the values of the function, leaving its gradient norms
no larger than before. This is useful for both Gauss's law and
the continuity equation. The error in a unit charge is uniform.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real
variable {k ε : ℝ}

private theorem cutoff (he : 0 < ε) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ u, HasDerivAt F (G u) u) ∧
      (∀ u, G u ∈ Icc (0:ℝ) 1) ∧ (∀ u ∈ Icc 0 (ε/2), F u = 0) ∧
      ∀ u : ℝ, 0 ≤ u → 0 ≤ F u ∧ F u ≤ u ∧ u - ε ≤ F u := by
  have dis : Disjoint (Iic (ε/2)) (Ici ε) := disjoint_left.mpr fun _ h g =>
    (show ε/2 < ε by linarith).not_ge (g.trans h)
  obtain ⟨G, hz, ho, bounds⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_Iic isClosed_Ici dis
  let F (u) := ∫ x in (0:ℝ)..u, G x
  have der (u) : HasDerivAt F (G u) u :=
    intervalIntegral.integral_hasDerivAt_right (G.continuous.intervalIntegrable _ _)
      G.continuous.stronglyMeasurable.stronglyMeasurableAtFilter G.continuous.continuousAt
  have pos (u) (h : 0 ≤ u) : 0 ≤ F u :=
    intervalIntegral.integral_nonneg h fun x _ => (bounds x).1
  refine ⟨F, G, contDiff_one_iff_deriv.mpr ⟨fun u => (der u).differentiableAt, ?_⟩,
    der, bounds, ?_, ?_⟩
  · rw [show deriv F = G from funext fun u => (der u).deriv]
    exact G.continuous
  · intro u hu
    refine Eq.trans (b := ∫ _ in (0:ℝ)..u, (0:ℝ)) ?_ intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun t ht => hz (ht.2.trans hu.2)
  intro u h
  refine ⟨pos u h, ?_, ?_⟩
  · have j := intervalIntegral.integral_mono_on h (G.continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1:ℝ)) (μ := volume)) fun x _ => (bounds x).2
    simpa [F] using j
  · rcases le_total u ε with le | le
    · exact (sub_nonpos.mpr le).trans (pos u h)
    have eq : (∫ x in ε..u, G x) = u-ε := by
      have h' : (∫ x in ε..u, G x) = ∫ _ in ε..u, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le le]
        exact fun x hx => ho hx.1
      simp [h']
    have a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (G.continuous.intervalIntegrable 0 ε) (G.continuous.intervalIntegrable ε u)
    rw [eq] at a
    exact (le_add_of_nonneg_left (pos ε he.le)).trans_eq a

private theorem weight_compact {F : ℝ → ℝ} (hk : 0 < k) (he : 0 < ε)
    (flat : ∀ u ∈ Icc 0 (ε / 2), F u = 0) :
    HasCompactSupport (fun x => F (radialWeight k x)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) (√((ε/2)⁻¹) / k)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  apply flat _ ⟨(radialWeight_range k x).1.le, ?_⟩
  have h := (div_lt_iff₀ hk).mp (hx.trans_le (radius3_compare x).1)
  have j := pow_le_pow_left₀ (sqrt_nonneg _) h.le 2
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_comm _ (k^2)] at j
  unfold radialWeight
  apply (inv_le_comm₀ (by positivity) (by positivity)).mpr
  exact j.trans (le_add_of_nonneg_left one_pos.le)

/-- Compact C¹ tests approximate the radial weight uniformly. They
satisfy its same bounds on both gradient norms without taking limits. -/
theorem radialWeight_tests_sharp (hk : 0 < k) (he : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ radialWeight k x ∧ radialWeight k x - ε ≤ f x) ∧
      (∀ x, ∑ i, pd f i x ^ 2 ≤ (3 * √3 * k / 8)^2) ∧
      (∑ i, ∫ x, pd f i x ^ 2) ≤ π^2/(2*k) := by
  obtain ⟨F, G, hf, der, range, flat, tests⟩ := cutoff he
  let f := F ∘ radialWeight k
  have c : ContDiff ℝ 1 f := hf.comp (radialWeight_smooth k)
  have cp : HasCompactSupport f := weight_compact hk he flat
  have d (x : Space) : ∑ i, pd f i x ^ 2 ≤ ∑ i, pd (radialWeight k) i x ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have e : pd f i x = G (radialWeight k x) * pd (radialWeight k) i x := by
      have h := ((radialWeight_smooth k).differentiable one_ne_zero x).hasFDerivAt
      unfold f
      rw [pd, ((der _).comp_hasFDerivAt x h).fderiv, smul_apply]
      rfl
    rw [e, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (range _).1 (range _).2)
  refine ⟨f, c, cp, fun x => tests _ (radialWeight_range k x).1.le,
    fun x => (d x).trans (radialWeight_slope_sharp hk x), ?_⟩
  obtain ⟨i, e⟩ := radialWeight_energy hk
  rw [← e, ← integral_finsetSum _ (fun j _ => grad_square c cp j)]
  exact integral_mono (integrable_finsetSum _ (fun j _ => grad_square c cp j)) i d

theorem radialWeight_tests (hk : 0 < k) (he : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ radialWeight k x ∧ radialWeight k x - ε ≤ f x) ∧
      (∀ x, ∑ i, pd f i x ^ 2 ≤ (2*k/3)^2) ∧
      (∑ i, ∫ x, pd f i x ^ 2) ≤ π^2/(2*k) := by
  obtain ⟨f, hf, cp, test, d, cost⟩ := radialWeight_tests_sharp hk he
  exact ⟨f, hf, cp, test, fun x => (d x).trans
    (pow_le_pow_left₀ (by positivity) (slope_rational hk) _), cost⟩

end Zitter.SelfField
