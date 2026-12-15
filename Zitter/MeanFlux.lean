/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockSpeed

/-!
# A finite divergence-free current has zero spatial integral

Use the bounded multiplier sin(k xᵢ) and let k tend to zero.
There is no first spatial moment assumption. This matters for
the magnetic zero mode, whose density decays only as r⁻⁴.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

private theorem pd_sine (k : ℝ) (i j : Fin 3) (x : Space) :
    pd (fun y => Real.sin (k * y i)) j x =
      if j = i then k * Real.cos (k*x i) else 0 := by
  have h := ((hasFDerivAt_apply i x (𝕜 := ℝ)).const_mul k).sin
  unfold pd
  erw [h.fderiv]
  by_cases e : j = i
  · simp [e, mul_comm]
  simp [e, Ne.symm e]

/-- No net spatial flow from a divergence-free integrable vector field. -/
theorem mean_flux_zero {F : Fin 3 → Space → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hi : ∀ i, Integrable (F i))
    (div : ∀ x, ∑ i, pd (F i) i x = 0) (j : Fin 3) :
    ∫ x, F j x = 0 := by
  let g (k : ℝ) (x : Space) := Real.cos (k*x j) * F j x
  have cont (k : ℝ) : Continuous (g k) :=
    (Real.continuous_cos.comp (continuous_const.mul (continuous_apply j))).mul (hf j).continuous
  have dom (k : ℝ) : ∀ᵐ x, ‖g k x‖ ≤ ‖F j x‖ := by
    filter_upwards with x
    unfold g
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have c : Continuous (fun k => ∫ x, g k x) := by
    apply continuous_of_dominated (fun k => (cont k).aestronglyMeasurable) dom (hi j).norm
    filter_upwards with x
    unfold g
    fun_prop
  have h (k : ℝ) (hk : k ≠ 0) : (∫ x, g k x) = 0 := by
    let f (x : Space) := Real.sin (k * x j)
    have d : ContDiff ℝ 1 f := by unfold f; fun_prop
    have u (i) : Integrable (fun x => f x * F i x) := by
      apply (hi i).norm.mono' (d.continuous.mul (hf i).continuous).aestronglyMeasurable
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have w : Integrable (g k) := (hi j).norm.mono' (cont k).aestronglyMeasurable (dom k)
    have e : (∫ x, k * g k x) = 0 := by
      apply spatial_divergence_zero (fun i => d.mul (hf i)) u (w.const_mul k)
      intro x
      simp only [pd_product (d.differentiable one_ne_zero) ((hf _).differentiable one_ne_zero),
        Finset.sum_add_distrib, ← Finset.mul_sum, div, mul_zero, zero_add]
      simp [f, pd_sine, g, mul_ite, mul_comm, mul_left_comm]
    rw [integral_const_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hk
  have v : (fun k => ∫ x, g k x) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact h k (ne_of_gt hk)
  have e := tendsto_nhds_unique (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    (tendsto_const_nhds.congr' v.symm)
  simpa [g] using e

theorem current_component_integrable (hψ : Continuous ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3) :
    Integrable (fun y => waveCurrent (ψ (slice t y)) j.succ) := by
  have c := (current_continuous j.succ).comp (hψ.comp (smooth_slice t).continuous)
  apply hi.mono' c.aestronglyMeasurable
  filter_upwards with y
  exact (PiLp.norm_apply_le (current3 (ψ (slice t y))) j).trans (causal_current _)

/-- At any fixed time with static density, the spatial current of a
finite Dirac wave integrates to zero in all three directions. -/
theorem static_mean_current (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (ht : ∀ y, firstD (fun z => waveCurrent (ψ z) 0) 0 (slice t y) = 0) (j : Fin 3) :
    ∫ y, waveCurrent (ψ (slice t y)) j.succ = 0 := by
  let F (k : Fin 3) (y : Space) := waveCurrent (ψ (slice t y)) k.succ
  have c (k) : ContDiff ℝ 1 (F k) :=
    (smooth_current k.succ).comp (hψ.comp (smooth_slice t))
  apply mean_flux_zero c (current_component_integrable hψ.continuous hi) _ j
  intro y
  have e := current_divergence eq hψ (slice t y)
  rw [Fin.sum_univ_succ, ht, zero_add] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  exact pd_slice (((smooth_current i.succ).comp hψ).differentiable one_ne_zero) t y i

end Zitter.SelfField
