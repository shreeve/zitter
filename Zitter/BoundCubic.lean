/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEnergyFloor

/-!
# A lower bound on the missing charge without a fourth moment
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z E r C A a : ℝ} {V P Q : ℝ → ℝ}

/-- Tangent bound for the third moment with the fourth power absorbed.
The parameter a may be chosen as a lower limit on the rms radius. -/
theorem cubic_tangent (ha : 0 ≤ a) (hs : 0 ≤ A) (hr : 0 ≤ r) :
    (3 / 2 * a * r ^ 2 - a ^ 3 / 2 - 9 / 10 * A * a * r ^ 3) / 12 ≤
      max 0 (r ^ 3 / 12 - A * (r ^ 4 / 20)) := by
  have b := mul_nonneg (sq_nonneg (r - a)) (show 0 ≤ 2 * r + a by positivity)
  rcases le_total r (3 / 2 * a) with i|i
  · apply le_max_of_le_right
    linarith only [b, mul_le_mul_of_nonneg_right i (show 0 ≤ A * r ^ 3 by positivity)]
  rcases le_total (3 * A * r) 5 with g|g
  · apply le_max_of_le_right
    linarith only [mul_le_mul_of_nonneg_right i
      (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr g)), show 0 ≤ a ^ 3 by positivity]
  apply le_max_of_le_left
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ a * r ^ 2),
    show 0 ≤ a ^ 3 by positivity]

def singleLoss (P Q : ℝ → ℝ) (R : ℝ≥0) (r : ℝ) :=
  (1 - r / max r (R : ℝ)) * density P Q r

theorem singleLoss_bounds (P Q : ℝ → ℝ) (R : ℝ≥0) (hr : 0 < r) :
    0 ≤ singleLoss P Q R r ∧ singleLoss P Q R r ≤ density P Q r := by
  have a : 0 ≤ density P Q r := by unfold density; positivity
  have b := hr.trans_le (le_max_left r (R : ℝ))
  exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one b).mpr (le_max_left _ _))) a,
    mul_le_of_le_one_left a (sub_le_self _ (div_nonneg hr.le b.le))⟩

theorem singleLoss_floor (ha : 0 ≤ a) (hs : 0 ≤ A) (hc : 0 ≤ C)
    (lower : ∀ r, 0 < r → C * (r ^ 2 * (1 - A * r)) ≤ density P Q r) (R : ℝ≥0)
    (i : IntegrableOn (singleLoss P Q R) (Ioi 0)) :
    C * ((3 / 2 * a * (R : ℝ) ^ 2 - a ^ 3 / 2 - 9 / 10 * A * a * (R : ℝ) ^ 3) / 12) ≤
    ∫ r in Ioi (0 : ℝ), singleLoss P Q R r := by
  have u := shell_power (s := ((3 : ℕ) : ℝ)) (by norm_num) R
  have v := shell_power (s := ((4 : ℕ) : ℝ)) (by norm_num) R
  rw [Real.rpow_natCast] at u v
  have k : IntegrableOn (fun r => unitKernel 3 R r - A * unitKernel 4 R r) (Ioi 0) := by
    norm_num at u v
    exact u.1.integrable.sub (v.1.integrable.const_mul A)
  have t := setIntegral_mono_on (k.integrable.const_mul C) i measurableSet_Ioi (fun r hr => by
    have e := mul_le_mul_of_nonneg_left (lower r hr)
      (sub_nonneg.mpr ((div_le_one ((mem_Ioi.mp hr).trans_le
        (le_max_left r (R : ℝ)))).mpr (le_max_left _ _)))
    refine le_trans (le_of_eq ?_) e
    rw [unitKernel, unitKernel, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
      show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    ring)
  norm_num at u v
  rw [integral_const_mul, integral_sub u.1 (v.1.integrable.const_mul A),
    integral_const_mul, u.2, v.2] at t
  refine (mul_le_mul_of_nonneg_left (cubic_tangent ha hs R.coe_nonneg) hc).trans ?_
  rw [mul_max_of_nonneg _ _ hc, mul_zero]
  exact max_le (setIntegral_nonneg measurableSet_Ioi
    (fun _ hr => (singleLoss_bounds P Q R hr).1)) t

end Zitter.BoundElectron
