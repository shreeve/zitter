/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinInterior

/-!
# A quadratic bound for the reciprocal point exponential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {r z : ℝ}

theorem exponential_numerator (h : 0 ≤ r) :
    0 ≤ (r - 2) * exp r + r + 2 := by
  let F := fun x => (x - 2) * exp x + x + 2
  have d (x : ℝ) : HasDerivAt F ((x - 1) * exp x + 1) x := by
    refine (((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2).congr_deriv ?_
    ring
  have t : Monotone F := monotone_of_hasDerivAt_nonneg d (fun x => by
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, exp_zero] at k
    change 0 ≤ (x - 1) * exp x + 1
    linarith only [k])
  simpa [F] using t h

/-- The second-order remainder divided by the square increases. -/
theorem exponential_secant : MonotoneOn (fun x => (exp x - 1 - x) / x ^ 2) (Ioi (0 : ℝ)) := by
  have d (x : ℝ) (h : 0 < x) : HasDerivAt (fun y => (exp y - 1 - y) / y ^ 2)
      (((x - 2) * exp x + x + 2) / x ^ 3) x := by
    refine ((((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)).fun_div
      ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 h.ne')).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hr => (d _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => (d _ (interior_subset hr)).hasDerivWithinAt)
    (fun _ hr => div_nonneg (exponential_numerator (mem_Ioi.mp (interior_subset hr)).le)
      (pow_nonneg (mem_Ioi.mp (interior_subset hr)).le 3))

theorem tin_exp_bound (h : 0 < r) (u : r ≤ 5) (b : z ≤ 0.3648677) :
    exp (2 * z * r) ≤ 1 + 0.73 * r + 1.5 * r ^ 2 := by
  have t : exp 3.65 ≤ (42 : ℝ) := by
    have v := mul_le_mul (le_refl (exp 3.65)) (add_one_le_exp 0.35)
      (by norm_num) (exp_pos _).le
    rw [← Real.exp_add, show (3.65 : ℝ) + 0.35 = (4 : ℕ) * 1 by norm_num, exp_natCast_mul] at v
    linarith only [v, pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4]
  refine le_trans (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right b h.le, h] : 2 * z * r ≤ 0.73 * r)) ?_
  have x : 0 < 0.73 * r := by positivity
  have j := exponential_secant (mem_Ioi.mpr x)
    (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3.65)) (by linarith)
  rw [div_le_div_iff₀ (sq_pos_of_pos x) (by norm_num)] at j
  linarith only [j, mul_le_mul_of_nonneg_right t (sq_nonneg r), sq_nonneg r]

end Zitter.BoundElectron
