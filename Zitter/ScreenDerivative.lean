/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenPolarization

/-!
# Differentiating the exact one-loop expression

The integrand and its logarithmic derivative extend continuously
to x = 0. Differentiate under the integral for x positive using
a single bound on the whole interval of Feynman parameters.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {x y : ℝ}

private def arg (x y : ℝ) := 1 + max 0 x * max 0 (vpPair y)

private theorem arg_cont : Continuous (Function.uncurry arg) := by
  unfold Function.uncurry arg
  fun_prop

private theorem arg_ne (p : ℝ × ℝ) : Function.uncurry arg p ≠ 0 := by
  unfold Function.uncurry arg
  positivity

private theorem arg_eq (hx : 0 ≤ x) (hy : y ∈ [[(0 : ℝ), 1]]) :
    arg x y = 1 + x * vpPair y := by
  rw [uIcc_of_le zero_le_one] at hy
  rw [arg, max_eq_right hx, max_eq_right (vpPair_range hy).1]

theorem vp_log_cont : ContinuousOn vpLog (Ici 0) := by
  let F (x y : ℝ) := 6 * vpPair y * log (arg x y)
  have h : Continuous (Function.uncurry F) := by
    exact (show Continuous (fun p : ℝ × ℝ => 6 * vpPair p.2) by fun_prop).mul
      (arg_cont.log arg_ne)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 1).continuousOn.congr ?_
  intro x hx
  exact intervalIntegral.integral_congr (fun y hy => by unfold F; rw [arg_eq hx hy])

theorem vp_slope_cont : ContinuousOn vpSlope (Ici 0) := by
  let F (x y : ℝ) := 6 * vpPair y * (x * vpPair y / arg x y)
  have h : Continuous (Function.uncurry F) := by
    exact (show Continuous (fun p : ℝ × ℝ => 6 * vpPair p.2) by fun_prop).mul
      ((show Continuous (fun p : ℝ × ℝ => p.1 * vpPair p.2) by fun_prop).div arg_cont arg_ne)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 1).continuousOn.congr ?_
  intro x hx
  exact intervalIntegral.integral_congr (fun y hy => by unfold F; rw [arg_eq hx hy])

theorem vp_log_deriv (hx : 0 < x) : HasDerivAt vpLog (vpSlope x / x) x := by
  let F (x y : ℝ) := 6 * vpPair y * log (1 + x * vpPair y)
  let G (x y : ℝ) := 6 * vpPair y * (vpPair y / (1 + x * vpPair y))
  have hm (t : ℝ) : Measurable (F t) := by unfold F vpPair; fun_prop
  have hn : Measurable (G x) := by unfold G vpPair; fun_prop
  have he (t y : ℝ) (ht : 0 < t) (hy : y ∈ Ι (0 : ℝ) 1) :
      vpPair y ∈ Icc 0 1 ∧ 1 ≤ 1 + t * vpPair y := by
    rw [uIoc_of_le zero_le_one] at hy
    have h := vpPair_range (Ioc_subset_Icc_self hy)
    exact ⟨h, le_add_of_nonneg_right (mul_nonneg ht.le h.1)⟩
  have hd : HasDerivAt vpLog (∫ y in (0 : ℝ)..1, G x y) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun _ => 6) (Ioi_mem_nhds hx)
      (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
      (vp_integrable hx.le).1 hn.aestronglyMeasurable ?_
      (continuous_const.intervalIntegrable _ _) ?_).2
    · filter_upwards with y hy t ht
      obtain ⟨h1, h2⟩ := he t y ht hy
      have h3 : vpPair y / (1 + t * vpPair y) ≤ 1 :=
        (div_le_one (zero_lt_one.trans_le h2)).mpr (h1.2.trans h2)
      have h4 := h1.1
      have h5 := zero_lt_one.trans_le h2
      unfold G
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) h3).trans (by linarith [h1.2])
    · filter_upwards with y hy t ht
      have h := (zero_lt_one.trans_le (he t y ht hy).2).ne'
      refine ((((hasDerivAt_id' t).mul_const (vpPair y)).const_add 1).log h).const_mul
        (6 * vpPair y) |>.congr_deriv ?_
      unfold G
      ring
  apply hd.congr_deriv
  rw [eq_div_iff hx.ne', ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr (fun y _ => by unfold G; ring)

end Zitter.MassScale
