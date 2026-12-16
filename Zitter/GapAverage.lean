/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Averaging away the singular initial point

For Y = (x M)' recover M by a running average. This makes the
integral equation regular at zero. We record the calculus and
exponentially weighted estimates used for existence.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Average over the segment from 0 to x, including its continuous
value at 0. All averages below are applied to continuous functions. -/
def gapAverage (Y : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Y (x * t)

variable {Y Z : ℝ → ℝ} {c x D : ℝ}

theorem gapAverage_zero (Y : ℝ → ℝ) : gapAverage Y 0 = Y 0 := by
  simp [gapAverage, intervalIntegral.integral_const]

theorem gapAverage_continuous (hy : Continuous Y) : Continuous (gapAverage Y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t => Y (u * t)) (by unfold Function.uncurry; fun_prop) _ _

theorem gapAverage_eq (Y : ℝ → ℝ) (hx : x ≠ 0) :
    gapAverage Y x = (∫ t in (0 : ℝ)..x, Y t) / x := by
  unfold gapAverage
  rw [intervalIntegral.integral_comp_mul_left _ hx, mul_zero, mul_one, smul_eq_mul]
  ring

theorem gapAverage_deriv (hy : Continuous Y) (hx : x ≠ 0) :
    HasDerivAt (gapAverage Y) ((Y x - gapAverage Y x) / x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable 0 x)
    (hy.stronglyMeasurableAtFilter _ _) hy.continuousAt
  refine (((hd.fun_div (hasDerivAt_id' x) hx).congr_deriv ?_).congr_of_eventuallyEq ?_)
  · rw [gapAverage_eq _ hx]
    field_simp
  · filter_upwards [isOpen_ne.mem_nhds hx] with t ht using gapAverage_eq Y ht

/-- The weighted sup bound passes to the running average unchanged. -/
theorem gapAverage_bound (hy : Continuous Y) (hz : Continuous Z)
    (hc : 0 ≤ c) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc 0 x, |Y t - Z t| ≤ exp (c * t) * D) :
    |gapAverage Y x - gapAverage Z x| ≤ exp (c * x) * D := by
  unfold gapAverage
  have hi : Continuous (fun t => Y (x * t)) := by fun_prop
  have hj : Continuous (fun t => Z (x * t)) := by fun_prop
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  have h1 (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) : ‖Y (x * t) - Z (x * t)‖ ≤ exp (c * x) * D := by
    rw [uIoc_of_le zero_le_one] at ht
    have hu := mul_le_of_le_one_right hx ht.2
    rw [Real.norm_eq_abs]
    exact (h _ ⟨mul_nonneg hx ht.1.le, hu⟩).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hc)) hd)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h1

/-- Integration gains the reciprocal of the exponential weight.
The factor two gives the contraction used below. -/
theorem gap_integral_bound (hy : Continuous Y) (hz : Continuous Z)
    (hd : 0 ≤ D) (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc 0 x, |Y t - Z t| ≤ (c / 2) * (exp (c * t) * D)) :
    |(∫ t in (0 : ℝ)..x, Y t) - ∫ t in (0 : ℝ)..x, Z t| ≤ exp (c * x) * (D / 2) := by
  let F (t : ℝ) := (c / 2) * (exp (c * t) * D)
  have hf : Continuous F := by unfold F; fun_prop
  have he : (∫ t in (0 : ℝ)..x, F t) = exp (c * x) * (D / 2) - exp (c * 0) * (D / 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => exp (c * t) * (D / 2)) _ (hf.intervalIntegrable _ _)
    intro t _
    refine (((hasDerivAt_id' t).const_mul c).exp.mul_const (D / 2)).congr_deriv ?_
    dsimp [F]
    ring
  rw [← intervalIntegral.integral_sub (hy.intervalIntegrable _ _) (hz.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs hx).trans
    ((intervalIntegral.integral_mono_on hx ((hy.sub hz).abs.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) h).trans (he.le.trans (sub_le_self _ (by positivity))))

end Zitter.MassScale
