/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Two moments of the one-loop Feynman parameter

On 0 ≤ y ≤ 1 the density 6 y (1 - y) has integral one and
mean log(y (1 - y)) equal to -5/3. Its vanishing at both
endpoints removes the logarithmic singularities.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Product of the two Feynman parameters. -/
def vpPair (y : ℝ) := y * (1 - y)

@[fun_prop]
theorem vpPair_cont : Continuous vpPair := by unfold vpPair; fun_prop

theorem vpPair_range {y : ℝ} (hy : y ∈ Icc 0 1) : vpPair y ∈ Icc 0 1 := by
  unfold vpPair
  exact ⟨mul_nonneg hy.1 (sub_nonneg.mpr hy.2),
    (mul_le_of_le_one_right hy.1 (sub_le_self _ hy.1)).trans hy.2⟩

theorem vp_normalization : (∫ y in (0 : ℝ)..1, 6 * vpPair y) = 1 := by
  have h (y : ℝ) : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * vpPair y) y := by
    have he := hasDerivAt_id' y
    refine (((he.fun_pow 2).const_mul 3).sub ((he.fun_pow 3).const_mul 2)).congr_deriv ?_
    unfold vpPair
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous (fun y => 6 * vpPair y) by fun_prop).intervalIntegrable _ _)]
  norm_num

private theorem one_side : (∫ y in (0 : ℝ)..1, 6 * vpPair y * log y) = -(5 / 6) := by
  let F (y : ℝ) := (3 * y - 2 * y ^ 2) * (y * log y) - 1.5 * y ^ 2 + 2 / 3 * y ^ 3
  have c1 : Continuous F := by
    unfold F
    have h := continuous_mul_log
    fun_prop
  have c2 : Continuous (fun y => 6 * vpPair y * log y) := by
    have hh : (fun y => 6 * vpPair y * log y) =
        (fun y => 6 * (1 - y) * (y * log y)) := by
      funext y
      unfold vpPair
      ring
    rw [hh]
    fun_prop
  have hd (y : ℝ) (hy : y ∈ Ioo 0 1) : HasDerivAt F (6 * vpPair y * log y) y := by
    have he := hasDerivAt_id' y
    have h1 := (he.const_mul 3).sub ((he.fun_pow 2).const_mul 2)
    have h2 := h1.fun_mul (hasDerivAt_mul_log hy.1.ne')
    refine ((h2.sub ((he.fun_pow 2).const_mul 1.5)).add
      ((he.fun_pow 3).const_mul (2 / 3))).congr_deriv ?_
    simp only [vpPair, Pi.sub_apply]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    c1.continuousOn hd (c2.intervalIntegrable _ _)]
  norm_num [F]

theorem vp_log_moment : (∫ y in (0 : ℝ)..1, 6 * vpPair y * log (vpPair y)) = -(5 / 3) := by
  let F (y : ℝ) := 6 * vpPair y * log y
  have h (y : ℝ) : 6 * vpPair y * log (vpPair y) = F y + F (1 - y) := by
    unfold F vpPair
    by_cases h1 : y = 0
    · simp [h1]
    by_cases h2 : 1 - y = 0
    · simp [h2]
    rw [log_mul h1 h2]
    ring
  have cf : Continuous F := by
    have he : F = (fun y => 6 * (1 - y) * (y * log y)) := by
      funext y
      unfold F vpPair
      ring
    rw [he]
    fun_prop
  have cg : Continuous (fun y : ℝ => F (1 - y)) := by fun_prop
  simp_rw [h]
  rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  unfold F
  rw [one_side]
  norm_num

end Zitter.MassScale
