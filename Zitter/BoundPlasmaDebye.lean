/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaMultiplet

/-!
# The Debye potential and its enclosed charge
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


/-- Static Debye-Hueckel potential with screening length d.
The length and energy units are the reduced Compton length
and the rest energy of the electron. -/
def debye (z d r : ℝ) := -z * exp (-(r / d)) / r

def debyeCharge (z d r : ℝ) := z * ((1 + r / d) * exp (-(r / d)))

theorem debye_gauss (z d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    HasDerivAt (debye z d) (debyeCharge z d r / r ^ 2) r := by
  have t := (((hasDerivAt_id' r).div_const d).neg.exp.const_mul (-z)).div
    (hasDerivAt_id' r) hr.ne'
  refine t.congr_deriv ?_
  simp only [Pi.neg_apply,debyeCharge]
  field_simp
  ring

theorem debye_box (p : 0 < z) (hd : 0 < d) (hr : 0 < r) :
    point z r ≤ debye z d r ∧ debye z d r ≤ 0 := by
  have a := exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos hr hd).le)
  unfold debye point
  exact ⟨div_le_div_of_nonneg_right (le_mul_of_le_one_right
    (neg_nonpos.mpr p.le) a) hr.le,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (exp_pos _).le) hr.le⟩

theorem debye_live (p : 0 < z) (hd : 0 < d) (hr : 0 < r) :
    0 < debyeCharge z d r := by unfold debyeCharge; positivity

theorem debye_bound (p : 0 < z) (d r : ℝ) : debyeCharge z d r ≤ z := by
  rw [debyeCharge,exp_neg,← div_eq_mul_inv]
  exact mul_le_of_le_one_right p.le ((div_le_one (exp_pos _)).mpr (by
    linarith only [add_one_le_exp (r / d)]))

theorem debye_falls (p : 0 < z) (hd : 0 < d) :
    StrictAntiOn (debyeCharge z d) (Ioi 0) := by
  intro x hx y _ i
  have b := div_pos (mem_Ioi.mp hx) hd
  have l := div_lt_div_of_pos_right i hd
  have a := add_one_le_exp (y / d - x / d)
  rw [debyeCharge,debyeCharge,exp_neg,exp_neg,← div_eq_mul_inv,← div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ p
  rw [div_lt_div_iff₀ (exp_pos _) (exp_pos _),
    show exp (y / d) = exp (y / d - x / d) * exp (x / d) by rw [← exp_add,sub_add_cancel],
    ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  linarith only [mul_pos b (sub_pos.mpr l),mul_le_mul_of_nonneg_left a
    (show 0 ≤ 1 + x / d by positivity)]

end Zitter.BoundElectron.Parity
