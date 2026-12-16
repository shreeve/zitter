/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonKernel
import Zitter.HadronLog

/-!
# A one-sided remainder for virtual heavy leptons

For y at most 1/16 the first logarithmic correction to the normalized
kernel is an upper estimate. A second logarithmic term controls the
error with explicit sign and coefficient.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Set Real MeasureTheory Hadronic

variable {z y d : ℝ}

theorem weight_remainder (hy : 0 < y) (hu : y ≤ 1 / 16) :
    (1 - 3*y*(-log y - 25/12)) - weight y ∈ Icc 0 (21*y^2*(-log y)) := by
  have l : 0 ≤ -log y := neg_nonneg.mpr (log_nonpos hy.le (by linarith))
  have a : -log y ≤ log ((1+y)/y) := by
    rw [log_div (by positivity) hy.ne']
    linarith [log_nonneg (show 1 ≤ 1+y by linarith)]
  have b : log ((1+y)/y) ≤ -log y + y := by
    rw [log_div (by positivity) hy.ne']
    linarith [log_le_sub_one_of_pos (show 0 < 1+y by positivity)]
  obtain ⟨p,q⟩ := correction_log hy
  have lo : 3*(-log y-25/12) ≤ correction y := by linarith
  have hi : correction y ≤ 3*(-log y-25/12) + 21*y*(-log y) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1-2*y by linarith)
    have t : 0 ≤ 3-42*y := by linarith
    have r : 0 ≤ 19/2-12*y := by linarith
    linarith only [q,mul_le_mul_of_nonneg_left b (show 0 ≤ 1+4*y by positivity),
      mul_nonneg (mul_nonneg t hy.le) l, mul_nonneg r hy.le]
  rw [weight_formula hy]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left lo hy.le],
    by linarith only [mul_le_mul_of_nonneg_left hi hy.le]⟩

/-- The spectral moments multiplying successive powers of the mass ratio. -/
def profile (j : ℕ) (z : ℝ) := numerator z * inversePair z ^ j

/-- Logarithmic moment including the scale d. -/
def logProfile (j : ℕ) (d z : ℝ) := profile j z * (-log (d*inversePair z))

/-- Difference between the first logarithmic approximation and the
normalized exact integrand, with its sign fixed. -/
theorem integrand_remainder (hd : 0 < d) (hu : d ≤ 1 / 4) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (profile 0 z - 3*d*(logProfile 1 d z - 25/12 * profile 1 z)) -
      numerator z * weight (d * inversePair z) ∈ Icc 0 (21*d^2*logProfile 2 d z) := by
  have n := (numerator_pos hz).le
  have u : d*inversePair z ≤ 1/16 := by
    linarith [mul_le_mul hu (inverse_range hz).2 (inverse_range hz).1.le (by norm_num)]
  obtain ⟨l,r⟩ := weight_remainder (mul_pos hd (inverse_range hz).1) u
  unfold logProfile profile
  simp only [pow_one, pow_zero]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left l n],
    by linarith only [mul_le_mul_of_nonneg_left r n]⟩

end Zitter.ElectronLoop
