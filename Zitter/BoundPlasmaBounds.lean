/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaDebye

/-!
# Uniform control of the Debye potential as screening changes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem exp_drop (p : 0 ≤ a) (i : a ≤ b) : exp (-a) - exp (-b) ≤ b - a := by
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos (-a)).le
  rw [← exp_add,show -a + (a - b) = -b by ring] at t
  linarith only [t,mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr p))
    (sub_nonneg.mpr i)]

theorem exp_gap (p : 0 ≤ a) (q : 0 ≤ b) :
    |exp (-b) - exp (-a)| ≤ |a - b| := by
  rcases le_total a b with i|i
  · rw [abs_sub_comm (exp (-b)),abs_of_nonneg (sub_nonneg.mpr
      (exp_le_exp.mpr (neg_le_neg i))),abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr i)]
    exact exp_drop p i
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg i))),
    abs_of_nonneg (sub_nonneg.mpr i)]
  exact exp_drop q i

theorem debye_lip (p : 0 < z) (hd : 0 < d) (hb : 0 < b) (hr : 0 < r) :
    |debye z b r - debye z d r| ≤ |z / d - z / b| := by
  have w := exp_gap (div_pos hr hd).le (div_pos hr hb).le
  rw [show debye z b r - debye z d r =
      -(z / r * (exp (-(r / b)) - exp (-(r / d)))) by unfold debye; ring,
    show z / d - z / b = z / r * (r / d - r / b) by field_simp,
    abs_neg,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left w (abs_nonneg _)

theorem debye_short (p : 0 < z) (hd : 0 < d) (r : ℝ) :
    -debye z d r * r ^ 2 ≤ z * d := by
  have h : r / d ≤ exp (r / d) := by linarith only [add_one_le_exp (r / d)]
  rw [debye,exp_neg]
  field_simp
  exact (div_le_iff₀ hd).mp h |>.trans_eq (mul_comm _ _)

theorem debye_tail (z : ℝ) (hd : 0 < d) :
    Tendsto (fun r => -debye z d r * r ^ 2) atTop (𝓝 0) := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / d) (by positivity)).const_mul z
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [debye,rpow_one,show -(1 / d) * r = -(r / d) by ring]
  field_simp

end Zitter.BoundElectron.Parity
