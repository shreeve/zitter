/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenMoment

/-!
# The massive one-loop threshold at spacelike momentum

This Feynman-parameter expression is an input to the screened model.
The bounds are exact inequalities for that one-loop expression over
the full nonnegative axis. No control of higher loops is assumed.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {x y : ℝ}

/-- Shift of the inverse coupling for a single massive Dirac species in
units 3π/α, with charge defined at zero momentum and x = Q²/m². -/
def vpLog (x : ℝ) := ∫ y in (0 : ℝ)..1, 6 * vpPair y * log (1 + x * vpPair y)

/-- The slope x times the derivative of the shift. -/
def vpSlope (x : ℝ) :=
  ∫ y in (0 : ℝ)..1, 6 * vpPair y * (x * vpPair y / (1 + x * vpPair y))

theorem vp_at_zero : vpLog 0 = 0 ∧ vpSlope 0 = 0 := by simp [vpLog, vpSlope]

private theorem arg_pos (hx : 0 ≤ x) (hy : y ∈ Icc 0 1) :
    0 < 1 + x * vpPair y := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx (vpPair_range hy).1)

theorem vp_integrable (hx : 0 ≤ x) :
    IntervalIntegrable (fun y => 6 * vpPair y * log (1 + x * vpPair y)) volume 0 1 ∧
    IntervalIntegrable (fun y => 6 * vpPair y * (x * vpPair y / (1 + x * vpPair y)))
      volume 0 1 := by
  have cv : ContinuousOn (fun y => x * vpPair y) (Icc 0 1) := by fun_prop
  have ca := continuousOn_const (c := (1 : ℝ)) |>.add cv
  have cb : ContinuousOn (fun y => 6 * vpPair y) (Icc 0 1) := by fun_prop
  exact ⟨(cb.mul (ca.log (fun _ hy => (arg_pos hx hy).ne'))).intervalIntegrable_of_Icc
    zero_le_one, (cb.mul (cv.div ca (fun _ hy => (arg_pos hx hy).ne'))).intervalIntegrable_of_Icc
    zero_le_one⟩

theorem vp_slope_range (hx : 0 ≤ x) : vpSlope x ∈ Icc 0 1 := by
  have hc : Continuous (fun y => 6 * vpPair y) := by fun_prop
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro y hy
    have hp := (vpPair_range hy).1
    positivity
  · nth_rw 1 [← vp_normalization]
    apply intervalIntegral.integral_mono_on zero_le_one (vp_integrable hx).2
      (hc.intervalIntegrable _ _)
    intro y hy
    apply mul_le_of_le_one_right (mul_nonneg (by norm_num) (vpPair_range hy).1)
    exact (div_le_one (arg_pos hx hy)).mpr (by linarith)

theorem vp_slope_lower (hx : 0 < x) : 1 - 6 / x ≤ vpSlope x := by
  have hc : Continuous (fun y => 6 * vpPair y) := by fun_prop
  have h1 : (∫ y in (0 : ℝ)..1, 6 * vpPair y - 6 / x) = 1 - 6 / x := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), vp_normalization]
    simp [intervalIntegral.integral_const]
  rw [← h1]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hc.sub continuous_const).intervalIntegrable _ _) (vp_integrable hx.le).2 ?_
  intro y hy
  have hp := arg_pos hx.le hy
  rw [← mul_div_assoc, le_div_iff₀ hp]
  field_simp
  linarith

private theorem vp_compare (hx : 0 < x) (hy : y ∈ Icc 0 1) :
    let A := 6 * vpPair y * log x + 6 * vpPair y * log (vpPair y)
    6 * vpPair y * log (1 + x * vpPair y) ∈ Icc A (A + 6 / x) := by
  intro A
  rcases (vpPair_range hy).1.eq_or_lt with h | hp
  · unfold A
    simpa [← h] using (show 0 ≤ 6 / x by positivity)
  have h := mul_pos hx hp
  have h1 := log_le_log h (by linarith : x * vpPair y ≤ 1 + x * vpPair y)
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < (1 + x * vpPair y) / (x * vpPair y))
  rw [log_div (by positivity) h.ne', add_div, div_self h.ne', log_mul hx.ne' hp.ne'] at h2
  rw [log_mul hx.ne' hp.ne'] at h1
  have h3 : vpPair y * (1 / (x * vpPair y)) = 1 / x := by field_simp
  unfold A
  rw [show 6 / x = 6 * (1 / x) by ring]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 hp.le,
    mul_le_mul_of_nonneg_left h2 hp.le]

/-- The finite threshold correction is between zero and 6/x, including
the two Feynman parameter endpoints where the weight vanishes. -/
theorem vp_shift (hx : 0 < x) : vpLog x ∈ Icc (log x - 5 / 3) (log x - 5 / 3 + 6 / x) := by
  let A (y : ℝ) := 6 * vpPair y * log x + 6 * vpPair y * log (vpPair y)
  have c1 : Continuous (fun y => 6 * vpPair y) := by fun_prop
  have c2 : Continuous (fun y => 6 * vpPair y * log (vpPair y)) := by
    simp_rw [mul_assoc]
    fun_prop
  have ca : Continuous A := (c1.mul continuous_const).add c2
  have h1 : (∫ y in (0 : ℝ)..1, A y) = log x - 5 / 3 := by
    have c3 : Continuous (fun y => 6 * vpPair y * log x) := by fun_prop
    unfold A
    rw [intervalIntegral.integral_add (c3.intervalIntegrable _ _)
      (c2.intervalIntegrable _ _), intervalIntegral.integral_mul_const, vp_normalization,
      vp_log_moment]
    ring
  have h2 : (∫ y in (0 : ℝ)..1, A y + 6 / x) = log x - 5 / 3 + 6 / x := by
    rw [intervalIntegral.integral_add (ca.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), h1]
    simp [intervalIntegral.integral_const]
  constructor
  · rw [← h1]
    exact intervalIntegral.integral_mono_on zero_le_one (ca.intervalIntegrable _ _)
      (vp_integrable hx.le).1 (fun _ hy => (vp_compare hx hy).1)
  · rw [← h2]
    exact intervalIntegral.integral_mono_on zero_le_one (vp_integrable hx.le).1
      ((ca.add continuous_const).intervalIntegrable _ _) (fun _ hy => (vp_compare hx hy).2)

end Zitter.MassScale
