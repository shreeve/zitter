/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendProfiles

/-!
# Limiting axial spin at a fixed bend location

The density piles up near the two ends. The axial spin instead
converges to a truncated two-sided exponential, with no endpoint
atoms. Only the positive axis is needed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

theorem bendCore_limit (z : ℝ) :
    Tendsto (fun e => bendCore e z) (𝓝[>] 0) (𝓝 |z|) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun e : ℝ => 2 * e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).const_mul (2:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [Real.norm_eq_abs]
  exact bendCore_bound he z

private theorem bend_falloff {a : ℝ} (ha : 0 < a) :
    Tendsto (fun e : ℝ => exp (-(a / (5 * e ^ 6)))) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e : ℝ => a / (5 * e ^ 6)) (𝓝[>] 0) atTop := by
    have p := (tendsto_pow_atTop (α := ℝ) (n := 6) (by decide)).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    apply (p.const_mul_atTop (show 0 < a / 5 by positivity)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp only [Function.comp_apply, inv_pow]
    ring
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

theorem bendFlux_limit (hL : 0 < L) (hz : 0 ≤ z) :
    Tendsto (fun e => bendFlux e L z) (𝓝[>] 0)
      (𝓝 ((Iic L).indicator (fun t => exp (-t)) z)) := by
  have p := bendCore_limit z
  rw [abs_of_nonneg hz] at p
  have t := p.neg.rexp
  rcases le_or_gt z L with a|a
  · rw [indicator_of_mem a]
    apply t.congr'
    filter_upwards with e
    rw [bendFlux, bendExponent_center e (by rwa [abs_of_nonneg hz])]
  rw [indicator_of_notMem (not_le.mpr a)]
  have c := t.mul (bend_falloff (pow_pos (sub_pos.mpr a) 5))
  rw [mul_zero] at c
  apply c.congr'
  filter_upwards with e
  change exp (-bendCore e z) * exp (-((z - L) ^ 5 / (5 * e ^ 6))) = bendFlux e L z
  rw [bendFlux, bendExponent_right hL.le hz, max_eq_left (sub_nonneg.mpr a.le), neg_add,
      exp_add]

theorem bendFlux_limit_moment (hL : 0 < L) (n : ℕ) :
    Tendsto (fun e => ∫ z in Ioi 0, z ^ n * bendFlux e L z) (𝓝[>] 0)
      (𝓝 (∫ z in Ioc 0 L, z ^ n * exp (-z))) := by
  let f := (Iic L).indicator (fun z => z ^ n * exp (-z))
  have target : (∫ z in Ioi 0, f z) = ∫ z in Ioc 0 L, z ^ n * exp (-z) := by
    unfold f
    rw [setIntegral_indicator measurableSet_Iic]
    rfl
  rw [← target]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => exp 2 * (z ^ n * exp (-z)))
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (bendFlux_moment he L n).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have p : 0 < z := hz
    have h := bendFlux_pos e L z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm (exp 2)]
    refine mul_le_mul_of_nonneg_left ((bendFlux_bound he L z).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (exp_pos _).le
  · exact (axis_exp_integrable n).const_mul _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have p := (bendFlux_limit hL (show 0 ≤ z from le_of_lt hz)).const_mul (z ^ n)
  simpa only [f, Set.indicator, mul_ite, mul_zero] using p

theorem bendFlux_total_continuous (he : 0 < e) :
    Continuous (fun L => ∫ z in Ioi 0, bendFlux e L z) := by
  apply continuous_of_dominated (bound := fun z => exp (2 * e) * exp (-z))
  · exact fun L => (bendFlux_continuous he L).aestronglyMeasurable
  · exact fun L => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (bendFlux_pos _ _ _)]
      exact bendFlux_bound he L z
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  exact Eventually.of_forall (bendFlux_shift e)

end Zitter.SelfField
