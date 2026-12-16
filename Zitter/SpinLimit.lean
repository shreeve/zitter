/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Minkowski

/-!
# Optimizing the spin-width estimate

Let s be the magnitude of net polarization per unit of number,
and X the mean square coordinate in units of 1/(2|m|). The
exponential tests imply a logarithmic bound. A disk inequality
and a rational certificate at X ≤ 1 follow.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {s X : ℝ}

/-- Optimize the test at a = −log(1−s). The endpoint s = 1 is
obtained by sending a to infinity, without evaluating a divergent log. -/
theorem spin_log_bound (hs : 0 ≤ s) (hu : s ≤ 1)
    (h : ∀ a : ℝ, 0 ≤ a → a * s ≤ X/2 + (a - 1 + exp (-a))) :
    2 * (s + (1 - s) * log (1 - s)) ≤ X := by
  rcases hu.eq_or_lt with rfl | hlt
  · have e : 1 ≤ X/2 + 0 := by
      apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (1:ℝ)))
        (tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero)
      filter_upwards [eventually_ge_atTop 0] with a ha
      linarith only [h a ha]
    simpa using (show 2 ≤ X by linarith)
  have hp : 0 < 1 - s := by linarith
  have p := h (-log (1 - s)) (neg_nonneg.mpr (log_nonpos hp.le (by linarith)))
  rw [neg_neg, exp_log hp] at p
  linarith

/-- A circle contains the allowed pairs of polarization and
positive confinement. It is a consequence of the logarithmic bound. -/
theorem spin_disk_bound (hs : 0 ≤ s) (hu : s ≤ 1)
    (h : 2 * (s + (1 - s) * log (1 - s)) ≤ X) :
    s^2 + (max (1 - X/2) 0)^2 ≤ 1 := by
  by_cases z : 1 - X/2 ≤ 0
  · rw [max_eq_right z]
    nlinarith
  rw [max_eq_left (le_of_not_ge z)]
  rcases hu.eq_or_lt with rfl | hlt
  · norm_num at h
    linarith
  have hp : 0 < 1 - s := by linarith
  let a := -log (1 - s)
  have ha : 0 ≤ a := neg_nonneg.mpr (log_nonpos hp.le (by linarith))
  have v : 1 - X/2 ≤ (1+a)*(1 - s) := by unfold a; linarith
  have u := sq_le_sq₀ (le_of_not_ge z) (by positivity : 0 ≤ (1+a)*(1 - s)) |>.mpr v
  have e : exp a * (1 - s) = 1 := by
    rw [show a = -log (1 - s) from rfl, exp_neg, exp_log hp, inv_mul_cancel₀ hp.ne']
  have b := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg ha) hp.le
  rw [e] at b
  have p := mul_le_mul_of_nonneg_right b hp.le
  linarith only [u,p]

/-- A rational upper certificate using the degree-nine positive
Taylor sum at a = 42/25. This is a strict decimal bound, independent
of a numerical root finder. -/
theorem spin_unit_cap (hx : X ≤ 1)
    (h : ∀ a : ℝ, 0 ≤ a → a * s ≤ X/2 + (a - 1 + exp (-a))) :
    s < 0.81332 := by
  have t := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 42/25) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at t
  have z : exp (-(42/25)) < 0.186377 := by
    rw [exp_neg, inv_lt_comm₀ (by positivity) (by positivity)]
    linarith only [t]
  linarith only [h (42/25) (by norm_num), hx, z]

end Zitter.SelfField
