/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundInverse

/-!
# Rational enclosures for the tin consistency test
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {x q p a b u v : ℝ}

theorem tin_gamma (l : 1.862 ≤ p) (h : p ≤ 1.8625) : 1.72 ≤ Gamma (p + 1) := by
  have i : 1 ≤ p + 1 := by linarith
  have g : 0 < Gamma (p + 1) := Gamma_pos_of_pos (by linarith)
  have t := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := p + 1) (t := p + 1 + 1)
    (a := p - 1) (b := 2 - p) (by linarith) (by linarith) (by linarith) (by linarith)
    (by ring)
  rw [show (p - 1) * (p + 1) + (2 - p) * (p + 1 + 1) = ((2 : ℕ) : ℝ) + 1 by
    norm_num; ring, Gamma_nat_eq_factorial, Gamma_add_one (by linarith : p + 1 ≠ 0),
    Real.mul_rpow (by linarith) g.le, mul_left_comm, ← rpow_add g,
    show p - 1 + (2 - p) = 1 by ring, rpow_one] at t
  have k : (p + 1) ^ (2 - p) ≤ (1.16 : ℝ) := by
    refine (rpow_le_rpow_of_exponent_le i (by linarith : 2 - p ≤ 0.14)).trans
      ((rpow_le_rpow (by linarith) (by linarith : p + 1 ≤ 2.863)
        (by norm_num : (0 : ℝ) ≤ 0.14)).trans ?_)
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (50 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2.863),
      show (0.14 : ℝ) * (50 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  norm_num [Nat.factorial] at t
  linarith only [t, mul_le_mul_of_nonneg_right k g.le]

theorem tin_power (l : 1.862 ≤ p) : (0.00505 : ℝ) ^ p ≤ 0.000053 := by
  refine (rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 0.00505)
    (by norm_num) (by linarith : 175 / 94 ≤ p)).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (94 : ℕ) ≠ 0)).mp
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 0.00505),
    show (175 / 94 : ℝ) * (94 : ℕ) = ((175 : ℕ) : ℝ) by norm_num, rpow_natCast]
  norm_num

theorem tin_anchor (h : 0.002525 ≤ x) (l : 0.1375 ≤ q) (n : 0 ≤ u)
    (t : u ^ 80 ≤ (x / 0.002525) ^ 11) : u ≤ (x / 0.002525) ^ q := by
  have i : 1 ≤ x / 0.002525 := (one_le_div (by norm_num)).mpr h
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le i l)
  apply (pow_le_pow_iff_left₀ n (zero_le_one.trans (one_le_rpow i (by norm_num)))
    (by decide : (80 : ℕ) ≠ 0)).mp
  rw [← rpow_mul_natCast (zero_le_one.trans i),
    show (0.1375 : ℝ) * (80 : ℕ) = ((11 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact t

theorem tin_chord (h : 0.002525 ≤ a) (k : a < b) (l : 0.1375 ≤ q) (j : q ≤ 1)
    (t : 0 ≤ u) (s : 0 ≤ v) (tu : u ^ 80 ≤ (a / 0.002525) ^ 11)
    (tv : v ^ 80 ≤ (b / 0.002525) ^ 11) (d : a ≤ x) (e : x ≤ b) :
    (b - x) / (b - a) * u + (x - a) / (b - a) * v ≤ (x / 0.002525) ^ q := by
  have p := sub_pos.mpr k
  have i := div_nonneg (sub_nonneg.mpr e) p.le
  have o := div_nonneg (sub_nonneg.mpr d) p.le
  have f : 0 < a := by linarith
  have g := f.trans k
  have w := (Real.concaveOn_rpow (by linarith : 0 ≤ q) j).2
    (show a / 0.002525 ∈ Ici (0 : ℝ) from by rw [mem_Ici]; positivity)
    (show b / 0.002525 ∈ Ici (0 : ℝ) from by rw [mem_Ici]; positivity) i o
    (by field_simp; ring)
  simp only [smul_eq_mul] at w
  rw [show (b - x) / (b - a) * (a / 0.002525) + (x - a) / (b - a) * (b / 0.002525) =
    x / 0.002525 by field_simp; ring] at w
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (tin_anchor h l t tu) i)
    (mul_le_mul_of_nonneg_left (tin_anchor (h.trans k.le) l s tv) o)) w

end Zitter.BoundElectron
