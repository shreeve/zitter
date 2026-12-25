/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTin

/-!
# An integer certificate for the upper normalization of the point wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p : ℝ}

private def num : ℕ → ℕ
  | 0 => 1
  | n + 1 => num n * (10000000 * (n + 2))

private def den : ℕ → ℕ
  | 0 => 1
  | n + 1 => den n * (18621187 + 10000000 * (n + 1))

set_option maxRecDepth 2048 in
private theorem ratio_check : 100000000 * num 158 ≤ 2225263 * den 158 ∧ 0 < den 158 := by
  decide +kernel

/-- Move up the gamma recurrence before using log convexity.
The certificate bounds the product of (n+2)/(n+1+p) using integers. -/
private theorem ratio_step (l : 1.8621187 ≤ p) (n : ℕ) :
    Gamma (p + 1) * Gamma (n + 2) * den n ≤ Gamma (p + n + 1) * num n := by
  induction n with
  | zero => norm_num [num, den, Gamma_add_one, Gamma_one]
  | succ n ih =>
    have i := Nat.cast_nonneg (α := ℝ) n
    have a : 0 < Gamma (p + n + 1) := Gamma_pos_of_pos (by linarith)
    have b : 0 < (n : ℝ) + 2 := by positivity
    have t : (18621187 : ℝ) + 10000000 * (n + 1) ≤ (p + n + 1) * 10000000 := by
      linarith only [l]
    rw [num, den, Nat.cast_succ, show (n : ℝ) + 1 + 2 = n + 2 + 1 by ring,
      show p + (n + 1) + 1 = p + n + 1 + 1 by ring, Gamma_add_one b.ne',
      Gamma_add_one (show p + n + 1 ≠ 0 by linarith)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ih
      (show 0 ≤ (n + 2 : ℝ) * (18621187 + 10000000 * (n + 1)) by positivity),
      mul_le_mul_of_nonneg_right t
        (show 0 ≤ Gamma (p + n + 1) * num n * (n + 2 : ℝ) by positivity)]

private theorem gamma_chord (l : 1 < p) (h : p < 2) (n : ℕ) :
    Gamma (p + n + 1) ≤ Gamma (n + 2) * (n + 2 : ℝ) ^ (p - 1) := by
  have b : 0 < (n : ℝ) + 2 := by positivity
  have g := Gamma_pos_of_pos b
  have t := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := (n : ℝ) + 2) (t := n + 2 + 1) (a := 2 - p) (b := p - 1)
    b (by positivity) (by linarith) (by linarith) (by ring)
  rw [show (2 - p) * (n + 2 : ℝ) + (p - 1) * (n + 2 + 1) = p + n + 1 by ring,
    Gamma_add_one b.ne', Real.mul_rpow b.le g.le, mul_comm ((_ + _) ^ (p - 1)),
    ← mul_assoc, ← rpow_add g, show 2 - p + (p - 1) = 1 by ring, rpow_one] at t
  exact t

theorem tin_gamma_top (l : 1.8621187 ≤ p) (h : p ≤ 1.8621189) :
    Gamma (p + 1) ≤ 0.02225263 * (160 : ℝ) ^ (p - 1) := by
  have x := ratio_step l 158
  have q := gamma_chord (by linarith : 1 < p) (by linarith) 158
  have a := x.trans (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _))
  norm_num only [Nat.cast_ofNat, show (158 : ℝ) + 2 = 160 by norm_num] at a
  have g : 0 < Gamma 160 := Gamma_pos_of_pos (by norm_num)
  have b : (num 158 : ℝ) ≤ 0.02225263 * (den 158 : ℝ) := by
    have t : (100000000 : ℝ) * num 158 ≤ 2225263 * den 158 := by exact_mod_cast ratio_check.1
    linarith only [t]
  have d : (0 : ℝ) < den 158 := by exact_mod_cast ratio_check.2
  apply le_of_mul_le_mul_right _ (mul_pos g d)
  linarith only [a, mul_le_mul_of_nonneg_left b
    (mul_nonneg g.le (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 160) (p - 1)))]

end Zitter.BoundElectron
