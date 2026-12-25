/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGammaStep

/-!
# A certified lower normalization for the tin point state
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p z : ℝ}

private def num : ℕ → ℕ
  | 0 => 1
  | n + 1 => num n * (10000000 * (n + 2))

private def den : ℕ → ℕ
  | 0 => 1
  | n + 1 => den n * (18621189 + 10000000 * (n + 1))

set_option maxRecDepth 2048 in
private theorem ratio_check : 39610688 * den 80 ≤ 1000000000 * num 80 ∧ 0 < den 80 := by
  decide +kernel

private theorem ratio_step (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) (n : ℕ) :
    Gamma (p + n + 1) * num n ≤ Gamma (p + 1) * Gamma (n + 2) * den n := by
  induction n with
  | zero => norm_num [num, den, Gamma_add_one, Gamma_one]
  | succ n ih =>
    have i := Nat.cast_nonneg (α := ℝ) n
    have a : 0 < Gamma (p + n + 1) := Gamma_pos_of_pos (by linarith)
    have b : 0 < (n : ℝ) + 2 := by positivity
    have t : (p + n + 1) * 10000000 ≤ (18621189 : ℝ) + 10000000 * (n + 1) := by
      linarith only [h]
    rw [num, den, Nat.cast_succ, show (n : ℝ) + 1 + 2 = n + 2 + 1 by ring,
      show p + (n + 1) + 1 = p + n + 1 + 1 by ring, Gamma_add_one b.ne',
      Gamma_add_one (show p + n + 1 ≠ 0 by linarith)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ih
      (show 0 ≤ (n + 2 : ℝ) * (18621189 + 10000000 * (n + 1)) by positivity),
      mul_le_mul_of_nonneg_right t
        (show 0 ≤ Gamma (p + n + 1) * num n * (n + 2 : ℝ) by positivity)]

private theorem shifted_base (l : 1.8621187 ≤ p) :
    44.62893 ≤ (82 + (p - 1 - 1) / 2) ^ (p - 1) := by
  have q : (44.62893 : ℝ) ≤ 81.931059 ^ (619 / 718 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (718 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 81.931059),
      show (619 / 718 : ℝ) * (718 : ℕ) = ((619 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (4462893 : ℕ) ^ 718 * 1000000 ^ 619 ≤
      81931059 ^ 619 * 100000 ^ 718)
  refine q.trans ((rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 81.931059)
    (show 619 / 718 ≤ p - 1 by linarith)).trans ?_)
  exact rpow_le_rpow (by norm_num) (by linarith) (by linarith)

theorem tin_gamma_floor (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) :
    0.039610688 * 44.62893 ≤ Gamma (p + 1) := by
  have i := ratio_step l h 80
  norm_num only [Nat.cast_ofNat, show (80 : ℝ) + 2 = 82 by norm_num] at i
  have g : 0 < Gamma 82 := Gamma_pos_of_pos (by norm_num)
  have a : Gamma 82 * 44.62893 ≤ Gamma (p + 80 + 1) := by
    rw [show p + 80 + 1 = 82 + (p - 1) by ring]
    exact (mul_le_mul_of_nonneg_left (shifted_base l) g.le).trans
      (shifted_gamma_floor (by norm_num) (by linarith) (by linarith))
  have b : 0.039610688 * (den 80 : ℝ) ≤ num 80 := by
    have t : (39610688 : ℝ) * den 80 ≤ 1000000000 * num 80 := by exact_mod_cast ratio_check.1
    linarith only [t]
  have d : (0 : ℝ) < den 80 := by exact_mod_cast ratio_check.2
  apply le_of_mul_le_mul_right _ (mul_pos g d)
  linarith only [i, mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (num 80)),
    mul_le_mul_of_nonneg_left b g.le]

theorem tin_mass_floor (l : 1.8621187 ≤ 2 * root z) (h : 2 * root z ≤ 1.8621189)
    (hz : 0 < z) (u : z ≤ 0.3648677) : 4.35577 ≤ radialMass 1 z := by
  have q : (0.7297354 : ℝ) ^ (2055 / 718 : ℝ) ≤ 0.4058481 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (718 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 0.7297354),
      show (2055 / 718 : ℝ) * (718 : ℕ) = ((2055 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (3648677 : ℕ) ^ 2055 * 10000000 ^ 718 ≤
      4058481 ^ 718 * 5000000 ^ 2055)
  have v : (2 * z) ^ (2 * root z + 1) ≤ (0.7297354 : ℝ) ^ (2055 / 718 : ℝ) :=
    (rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans
      (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  rw [radialMass, one_mul, one_div, Real.inv_rpow (by positivity : 0 ≤ 2 * z),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith only [tin_gamma_floor l h, v.trans q]

end Zitter.BoundElectron
