/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronLog
import Zitter.HadronBounds

/-!
# A sub-ppm bound on spectral-shape uncertainty

The constants below cover a range of moments around published collision
data. They are outward bounds from exact rational inequalities.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory

variable {a c : ℝ}

private theorem exp14 : exp 14 = exp 1 ^ 14 := by
  simp

private theorem log_small (ha : 0.000000538 ≤ a) : log ((1+a)/a) ≤ 14.44 := by
  have ha' : 0 < a := by linarith
  have l : 2.71828 ^ 14 ≤ exp 14 := by
    rw [exp14]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have t : 1.55 ≤ exp 0.44 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [log_le_iff_le_exp (by positivity), show (14.44 : ℝ) = 14+0.44 by norm_num, exp_add]
  refine le_trans ?_ (mul_le_mul l t (by norm_num) (exp_pos _).le)
  rw [div_le_iff₀ ha']
  linarith

private theorem log_large (hc : 0 < c) (hu : c ≤ 0.00000089) :
    13.92 ≤ log ((1+c)/c) := by
  have l : exp 14 ≤ 2.718282 ^ 14 := by
    rw [exp14]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have t : 1.08 ≤ exp 0.08 := by linarith [add_one_le_exp 0.08]
  rw [le_log_iff_exp_le (by positivity), show (13.92 : ℝ) = 14-0.08 by norm_num, exp_sub]
  refine le_trans (div_le_div₀ (by norm_num) l (by norm_num) t) ?_
  rw [le_div_iff₀ hc]
  linarith

/-- Coefficients enclosing the two ends of the three-moment interval. -/
theorem correction_bounds (ha : a ∈ Icc (0.000000538 : ℝ) 0.000000549)
    (hc : 0 < c) (hu : c ≤ 0.00000089) :
    correction a ≤ 37.071 ∧ 35.51 ≤ correction c := by
  have hp : 0 < a := by linarith [ha.1]
  constructor
  · refine le_of_mul_le_mul_left ?_ (show 0 < 1-2*a by linarith [ha.2])
    exact (correction_log hp).2.trans (by
      linarith [mul_le_mul_of_nonneg_left (log_small ha.1)
        (show 0 ≤ 1+4*a by positivity), ha.2])
  · linarith [log_large hc hu, (correction_log hc).1]

/-- An outward interval valid across the whole input range. -/
theorem electron_window {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Moments μ a c) (ha : a ∈ Icc (0.000000538 : ℝ) 0.000000549)
    (hu : c ≤ 0.00000089) :
    (∫ y, weight y ∂μ) ∈ Icc (1 - 37.071*a) (1 - 35.51*a) := by
  obtain ⟨l,r⟩ := three_moments h
  obtain ⟨p,q⟩ := correction_bounds ha (h.positive.trans_le h.ordered) hu
  exact ⟨by linarith [mul_le_mul_of_nonneg_left p h.positive.le],
    by linarith [mul_le_mul_of_nonneg_left q h.positive.le]⟩

/-- Any two spectra agreeing on these inputs give results differing by
less than 0.86 parts per million relative to either one. Swap μ and ν for
the other direction. This is a bound on shape at fixed moments. -/
theorem shape_ppm {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Moments μ a c) (k : Moments ν a c) (ha : a ∈ Icc (0.000000538 : ℝ) 0.000000549)
    (hu : c ≤ 0.00000089) :
    (∫ y, weight y ∂μ) < 1.00000086 * ∫ y, weight y ∂ν := by
  linarith [(electron_window h ha hu).2, (electron_window k ha hu).1, ha.2]

end Zitter.Hadronic
