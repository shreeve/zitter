/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinExp

/-!
# An explicit exterior comparison function for the shell problem
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p r z : ℝ}

/-- On the interval from the test shell to 5 this is nonnegative,
with negative derivative at least as large as B divided by the squared
point wave. It bounds the nonlinear term in the exterior comparison. -/
def tinAux (p r : ℝ) :=
  40 + (0.3922 + 2.79 * r - 18 * r ^ 2 - 2.5 * r ^ 3) / r ^ p

def tinSlope (p r : ℝ) :=
  (p * 0.3922 + (p - 1) * 2.79 * r + (2 - p) * 18 * r ^ 2 +
    (3 - p) * 2.5 * r ^ 3) / (r * r ^ p)

theorem tin_aux_deriv (p : ℝ) (h : 0 < r) :
    HasDerivAt (tinAux p) (-tinSlope p r) r := by
  have d := hasDerivAt_id' r
  have j := Real.hasDerivAt_rpow_const (p := p) (Or.inl h.ne')
  refine ((((((d.const_mul 2.79).const_add 0.3922).sub ((d.pow 2).const_mul 18)).sub
    ((d.pow 3).const_mul 2.5)).fun_div j (rpow_pos_of_pos h _).ne').const_add 40).congr_deriv ?_
  simp only [tinSlope, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    rpow_sub_one h.ne']
  field_simp
  ring

theorem tin_aux_pos (l : 1.8621187 ≤ p) (j : p ≤ 1.8621189) (h : 0 < r) (u : r ≤ 5) :
    0 ≤ tinAux p r := by
  have t : r ^ (2 - p) ≤ (1.3 : ℝ) := by
    refine (rpow_le_rpow h.le u (by linarith : 0 ≤ 2 - p)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
      (by linarith : 2 - p ≤ 1 / 7)).trans ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (7 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5),
      show (1 / 7 : ℝ) * (7 : ℕ) = 1 by norm_num, rpow_one]
    norm_num
  rw [rpow_sub h, rpow_two, div_le_iff₀ (rpow_pos_of_pos h _)] at t
  rw [tinAux, ← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ (rpow_pos_of_pos h _)]
  linarith only [t, h, mul_le_mul_of_nonneg_right u (sq_nonneg r), rpow_pos_of_pos h p]

theorem tin_slope_bound (hz : z ∈ Icc 0.3648676 0.3648677) (h : 0 < r) (u : r ≤ 5) :
    1.863 + 0.73 / r ≤ tinSlope (2 * root z) r * ground 1 z r ^ 2 := by
  obtain ⟨l, j, _⟩ := tin_window hz
  rw [ground_sq _ _ h, one_mul, Real.exp_neg, tinSlope]
  have d := tin_exp_bound h u hz.2
  have p := exp_pos (2 * z * r)
  have n := rpow_pos_of_pos h (2 * root z)
  field_simp
  rw [show r * 2 * z = 2 * z * r by ring]
  linarith only [mul_le_mul_of_nonneg_left d
    (show 0 ≤ 0.73 + 1.863 * r by positivity), l,
    mul_le_mul_of_nonneg_right l h.le, mul_le_mul_of_nonneg_right j (sq_nonneg r),
    mul_le_mul_of_nonneg_right j (pow_nonneg h.le 3), h, sq_nonneg r, pow_nonneg h.le 3]

end Zitter.BoundElectron
