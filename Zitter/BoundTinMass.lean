/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinGamma

/-!
# Numerical constants for a shell at the measured tin radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p x z : ℝ}

theorem tin_power_floor (hx : 0 < x) {K : ℕ} (hk : 1 ≤ (2.7 : ℝ) ^ K * x)
    (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189)
    (n : 0 < 1 - (K : ℝ) * 0.0000501) :
    1 - (K : ℝ) * 0.0000501 ≤ x ^ (p - 54 / 29) := by
  have i := power_ceiling (p := -(p - 54 / 29)) (n := 0) hx hk
    (by push_cast; linarith) (by push_cast; linarith) n
  rw [pow_zero, Real.rpow_neg hx.le, one_div, inv_le_inv₀ (rpow_pos_of_pos hx _) n] at i
  exact i

theorem tin_radius_power (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) :
    0.000264 ≤ (0.01197658 : ℝ) ^ p := by
  have q : (0.000264072 : ℝ) ≤ 0.01197658 ^ (54 / 29 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (29 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 0.01197658),
      show (54 / 29 : ℝ) * (29 : ℕ) = ((54 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  have t := tin_power_floor (K := 5) (by norm_num : (0 : ℝ) < 0.01197658) (by norm_num)
    l h (by norm_num)
  have a := mul_le_mul q t (by norm_num) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 0.01197658), add_sub_cancel] at a
  exact le_trans (by norm_num) a

theorem tin_mass_den (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) (hz : 0.3648676 ≤ z) :
    0.40583 ≤ (2 * z) ^ (p + 1) := by
  have q : (0.405853 : ℝ) ≤ 0.7297352 ^ (83 / 29 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (29 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 0.7297352),
      show (83 / 29 : ℝ) * (29 : ℕ) = ((83 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  have t := tin_power_floor (K := 1) (by norm_num : (0 : ℝ) < 0.7297352) (by norm_num)
    l h (by norm_num)
  have a := mul_le_mul q t (by norm_num) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 0.7297352),
    show 83 / 29 + (p - 54 / 29) = p + 1 by ring] at a
  exact le_trans (by norm_num) (a.trans (rpow_le_rpow (by norm_num) (by linarith) (by linarith)))

theorem tin_gamma_num (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) :
    (160 : ℝ) ^ (p - 1) ≤ 79.476 := by
  have q : (160 : ℝ) ^ (25 / 29 : ℝ) ≤ 79.452 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (29 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 160),
      show (25 / 29 : ℝ) * (29 : ℕ) = ((25 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  have t := tin_power_floor (K := 6) (by norm_num : (0 : ℝ) < 160⁻¹) (by norm_num)
    l h (by norm_num)
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 160), le_inv_comm₀ (by norm_num)
    (by positivity)] at t
  have a := mul_le_mul q t (by positivity) (by norm_num)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 160),
    show 25 / 29 + (p - 54 / 29) = p - 1 by ring] at a
  exact le_trans a (by norm_num)

theorem tin_mass (l : 1.8621187 ≤ 2 * root z) (h : 2 * root z ≤ 1.8621189)
    (hz : 0.3648676 ≤ z) : radialMass 1 z ≤ 4.358 := by
  have i := (tin_gamma_top l h).trans
    (mul_le_mul_of_nonneg_left (tin_gamma_num l h) (by norm_num))
  have j := tin_mass_den l h hz
  rw [radialMass, one_mul, one_div, Real.inv_rpow (by linarith : 0 ≤ 2 * z),
    inv_mul_eq_div, div_le_iff₀ (by linarith only [j] : 0 < (2 * z) ^ (2 * root z + 1))]
  linarith only [i, j]

end Zitter.BoundElectron
