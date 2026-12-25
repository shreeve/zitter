/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRadius

/-!
# Rational enclosures for moment estimates in light ions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z x y X Y A B q p d L : ℝ} {n K : ℕ}

/-- Bound the very small change of exponent without trusting floating point.
Use (2.7)^K x >= 1 to certify log x >= -K. -/
theorem power_ceiling (hx : 0 < x) (hk : 1 ≤ (2.7 : ℝ) ^ K * x)
    (lo : (n : ℝ) - p ≤ d) (hi : p ≤ (n : ℝ)) (hd : 0 < 1 - K * d) :
    x ^ p ≤ x ^ n / (1 - K * d) := by
  have b : -(K : ℝ) ≤ log x := by
    rw [le_log_iff_exp_le hx, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have a : (2.7 : ℝ) ^ K ≤ exp (K : ℝ) := by
      rw [show exp (K : ℝ) = exp 1 ^ K by rw [← exp_natCast_mul, mul_one]]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    rw [mul_comm x]
    exact hk.trans (mul_le_mul_of_nonneg_right a hx.le)
  have a : 1 - K * d ≤ x ^ ((n : ℝ) - p) := by
    rw [Real.rpow_def_of_pos hx]
    linarith only [add_one_le_exp (log x * (n - p)),
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) K)]
  rw [le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left a (Real.rpow_pos_of_pos hx p).le).trans_eq
    (by rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast])

theorem cap_enclosure (hz : 0 < z) (hu : z < 1) (zu : z ≤ q)
    (hp : 1 < p) (ps : p ≤ 2 * root z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ix : x ≤ X) (iy : y ≤ Y)
    (ea : 2 * q ^ 2 * X / (p * (p + 1) * (p * (p - 1))) ≤ A)
    (eb : q ^ 2 * Y / ((p + 1) * (p + 2) * (p * (p - 1))) ≤ B) :
    energyCap z x ≤ A ∧ chargeCap z y ≤ B := by
  have := root_pos hz hu
  have pp : 0 < p := by linarith
  have pn : 0 < p - 1 := by linarith
  have xn := hx.trans ix
  have yn := hy.trans iy
  have g : p * (p - 1) ≤ Gamma (2 * root z + 1) :=
    le_trans (by gcongr) (normalization_floor (by linarith : 1 < 2 * root z)
      (by linarith [root_lt_one hz hu]))
  have hq := hz.trans_le zu
  refine ⟨le_trans ?_ ea, le_trans ?_ eb⟩
  · dsimp only [energyCap]
    gcongr
  · dsimp only [chargeCap]
    gcongr

theorem residual_enclosure (hz : 0 < z) (hu : z < 1) (hl : 0 < L)
    (hp : 1 + 2 * L < p) (ps : p ≤ 2 * root z)
    (hd : 0 < d) (dh : d ≤ 1 - root z) (hb : 0 ≤ B) (A : ℝ) :
    residualCap z L A B ≤
      (8 / 3) * (2 * B + 4 * (1 + 1 / L) * 3 * A ^ 2 / d) / (p - 1 - 2 * L) := by
  have := root_pos hz hu
  have h : 1 + 2 * root z ≤ 3 := by linarith [root_lt_one hz hu]
  have e : 0 < p - 1 - 2 * L := by linarith
  unfold residualCap
  gcongr

end Zitter.BoundElectron
