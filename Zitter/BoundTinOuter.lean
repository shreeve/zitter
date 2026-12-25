/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinPower

/-!
# A certificate for the outer part of the weighted electron integral
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {q x a b u : ℝ}

/-- A decreasing bound that uses the component ratio outside and the angular
identity near the origin. The argument is the dimensionless radius m z r. -/
def tinWeight (x : ℝ) := min 3 (1 + 0.00018 * (1 + 2 / x + 2 / x ^ 2))

theorem tin_weight_range (hx : 0 < x) : 0 ≤ tinWeight x ∧ tinWeight x ≤ 3 := by
  unfold tinWeight
  exact ⟨by positivity, min_le_left _ _⟩

theorem tin_weight_order : AntitoneOn tinWeight (Ioi 0) := by
  intro x hx y hy e
  have i := mem_Ioi.mp hx
  unfold tinWeight
  gcongr

theorem tin_exp (p : 0 < a) (h : u ≤ (1 + a / 64) ^ 64) (i : 0 ≤ 1 + 2 * x - a) :
    u * (1 + 2 * x - a) ≤ exp (2 * x) := by
  have v : u ≤ exp a := by
    have t : exp a = (exp (a / 64)) ^ 64 := by
      rw [← Real.exp_natCast_mul, show ((64 : ℕ) : ℝ) * (a / 64) = a by norm_num; ring]
    rw [t]
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (a / 64)]) _)
  refine (mul_le_mul_of_nonneg_right v i).trans ?_
  rw [show exp a * (1 + 2 * x - a) = exp a * (2 * x - a + 1) by ring]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem tin_linear (p : 0 < a) (l : a ≤ x) (h : x ≤ b) :
    0.12 + x * tinWeight x ≤
      0.12036 + 1.00018 * x + 0.00036 * ((a + b - x) / (a * b)) := by
  have i := p.trans_le l
  have j := i.trans_le h
  have k : 1 / x ≤ (a + b - x) / (a * b) := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  have v := mul_le_mul_of_nonneg_left (min_le_right (3 : ℝ)
    (1 + 0.00018 * (1 + 2 / x + 2 / x ^ 2))) i.le
  unfold tinWeight
  linarith only [v, k, show x * (1 + 0.00018 * (1 + 2 / x + 2 / x ^ 2)) =
    0.00036 + 1.00018 * x + 0.00036 * (1 / x) by field_simp; ring]

theorem tin_outer (h : 0.002525 ≤ x) (l : 0.1375 ≤ q) (j : q ≤ 1) :
    0.12 + x * tinWeight x ≤ 0.127575 * ((x / 0.002525) ^ q * exp (2 * x)) := by
  have p : 0 < x := by linarith
  rcases le_total x 0.0135 with i|i
  · have t := tin_chord (a := 0.002525) (b := 0.0135) (u := 1) (v := 1.259)
      le_rfl (by norm_num) l j (by norm_num) (by norm_num) (by norm_num) (by norm_num) h i
    have k := t.trans (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ exp (2 * x) by rw [one_le_exp_iff]; positivity))
    norm_num at k ⊢
    linarith only [k, mul_le_mul_of_nonneg_left (tin_weight_range p).2 p.le, i, h]
  rcases le_total x 0.12 with e|e
  · have t := tin_chord (a := 0.0135) (b := 0.12) (u := 1.259) (v := 1.7)
      (by norm_num) (by norm_num) l j (by norm_num) (by norm_num) (by norm_num) (by norm_num) i e
    have k := mul_le_mul t (add_one_le_exp (2 * x)) (by positivity) (by positivity)
    have y := tin_linear (by norm_num) i e
    norm_num at k y ⊢
    linarith only [y, k, p, sq_nonneg x]
  rcases le_total x 0.4 with d|d
  · have t := tin_chord (a := 0.12) (b := 0.4) (u := 1.7) (v := 2)
      (by norm_num) (by norm_num) l j (by norm_num) (by norm_num) (by norm_num) (by norm_num) e d
    have k := tin_exp (x := x) (a := 0.54) (u := 1.71) (by norm_num) (by norm_num) (by linarith)
    have v := mul_le_mul t k (mul_nonneg (by norm_num) (by linarith))
      (by positivity)
    have y := tin_linear (by norm_num) e d
    norm_num at v y ⊢
    linarith only [y, v, sq_nonneg (x - 0.22), sq_nonneg x, p]
  · have t := (tin_anchor (x := 0.4) (u := 2) (by norm_num) l (by norm_num) (by norm_num)).trans
      (rpow_le_rpow (by norm_num) (div_le_div_of_nonneg_right d (by norm_num)) (by linarith))
    have k := tin_exp (x := x) (a := 0.8) (u := 2.21) (by norm_num) (by norm_num) (by linarith)
    have v := mul_le_mul t k (mul_nonneg (by norm_num) (by linarith))
      (by positivity)
    linarith only [tin_linear (by norm_num) d le_rfl, v, d,
      show (0.4 + x - x) / (0.4 * x) ≤ 2.5 by field_simp; linarith]

end Zitter.BoundElectron
