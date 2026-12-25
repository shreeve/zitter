/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnTrace

/-!
# A lower bound on the nonlinear exterior correction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p r z : ℝ}

def snAux (p r : ℝ) :=
  (0.39188 + 2.7776 * r - 3.16948 * r ^ 2) / r ^ p

def snSlope (p r : ℝ) :=
  (p * 0.39188 + (p - 1) * 2.7776 * r + (2 - p) * 3.16948 * r ^ 2) / (r * r ^ p)

theorem sn_aux_deriv (p : ℝ) (h : 0 < r) :
    HasDerivAt (snAux p) (-snSlope p r) r := by
  have d := hasDerivAt_id' r
  have j := Real.hasDerivAt_rpow_const (p := p) (Or.inl h.ne')
  refine ((((d.const_mul 2.7776).const_add 0.39188).sub
    ((d.pow 2).const_mul 3.16948)).fun_div j (rpow_pos_of_pos h _).ne').congr_deriv ?_
  simp only [snSlope, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    rpow_sub_one h.ne']
  field_simp
  ring

theorem sn_zero (p : ℝ) : snAux p 1 = 0 := by norm_num [snAux]

theorem sn_aux_bound (hz : 0 < z) (h : 0 < r) (u : r ≤ 1) :
    0 ≤ snAux (2 * root z) r ∧ snAux (2 * root z) r * ground 1 z r ^ 2 ≤ 1.01 := by
  have d : 0 ≤ 0.39188 + 2.7776 * r - 3.16948 * r ^ 2 := by
    linarith only [u, mul_nonneg h.le (sub_nonneg.mpr u)]
  refine ⟨div_nonneg d (rpow_nonneg h.le _), ?_⟩
  rw [snAux, ground_sq _ _ h, ← mul_assoc, div_mul_cancel₀ _ (rpow_pos_of_pos h _).ne']
  refine (mul_le_of_le_one_right d (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans ?_
  linarith only [sq_nonneg (r - 0.44), sq_nonneg r, h]

theorem sn_aux_start (l : 1.8621187 ≤ p) : 1602.7 ≤ snAux p snR := by
  rw [snAux, le_div_iff₀ (rpow_pos_of_pos snR_pos p)]
  have d := sn_power l
  unfold snR at *
  linarith only [d]

theorem sn_slope_bound (hz : z ∈ Icc 0.3648676 0.3648677) (h : 0 < r) :
    snSlope (2 * root z) r * ground 1 z r ^ 2 ≤ 1.8621187 + 0.7297352 / r := by
  obtain ⟨l,j,_⟩ := tin_window hz
  have v : 1 + 0.7297352 * r ≤ exp (2 * z * r) := by
    linarith only [add_one_le_exp (2 * z * r), mul_le_mul_of_nonneg_right hz.1 h.le]
  rw [ground_sq _ _ h, one_mul, Real.exp_neg, snSlope]
  have p := exp_pos (2 * z * r)
  have n := rpow_pos_of_pos h (2 * root z)
  field_simp
  rw [show 2 * r * z = 2 * z * r by ring]
  linarith only [mul_le_mul_of_nonneg_left v
    (show 0 ≤ 0.7297352 + 1.8621187 * r by positivity), j,
    mul_le_mul_of_nonneg_right j h.le, mul_le_mul_of_nonneg_right l (sq_nonneg r), h, sq_nonneg r]

end Zitter.BoundElectron
