/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiShape

/-!
# A common integrable bound through the sharp endpoint
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem shape_cut (hx : x ≠ 1) :
    ContinuousOn (fun t => shapeRadial t x) (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have k : (fun t => shapeRadial t x) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t => x ^ 2 / (1 + exp ((x - 1) * t⁻¹ + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have i := mem_Ioi.mp ht
      rw [shapeRadial, ite_eq_right i.ne', fermiRadial, fermiInverse, one_mul]
      congr 3
      field_simp
      ring
    apply (tendsto_congr' k).mpr
    rw [shapeRadial, ite_eq_left rfl]
    rcases lt_or_gt_of_ne hx with l|l
    · have a := tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (1 : ℝ)
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr l)))
      rw [indicator_of_mem (mem_Iic.mpr l.le)]
      simpa only [Pi.div_def, Function.comp_def, add_zero, div_one] using
        (tendsto_const_nhds (x := x ^ 2)).div (a.const_add 1) (by norm_num)
    rw [indicator_of_notMem (notMem_Iic.mpr l)]
    have a := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr l)))
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 a)
  have j : ContinuousAt (fun t : ℝ => x ^ 2 / (1 + exp ((x - (1 - t)) / t))) t := by
    fun_prop (disch := first | exact h.ne' | positivity)
  apply ContinuousAt.continuousWithinAt
  refine j.congr ?_
  filter_upwards [lt_mem_nhds h] with t ht
  rw [shapeRadial, ite_eq_right (mem_Ioi.mp ht).ne', fermiRadial, fermiInverse, one_mul]

theorem shape_majorant (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ‖shapeRadial t x‖ ≤ exp 1 * (x ^ 2 * exp (-1 * x)) := by
  have p := sq_nonneg x
  rw [mul_left_comm, ← exp_add, neg_one_mul, ← sub_eq_add_neg]
  have k (i : x ≤ 1) : x ^ 2 ≤ x ^ 2 * exp (1 - x) :=
    le_mul_of_one_le_right p (Real.one_le_exp (sub_nonneg.mpr i))
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, shapeRadial, ite_eq_left rfl]
    rcases le_or_gt x 1 with i|i
    · rw [indicator_of_mem (mem_Iic.mpr i), Real.norm_of_nonneg p]
      exact k i
    rw [indicator_of_notMem (notMem_Iic.mpr i), norm_zero]
    positivity
  rw [shapeRadial, ite_eq_right h.ne', fermiRadial, fermiInverse, one_mul,
    Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt x 1 with i|i
  · exact (div_le_self p (le_add_of_nonneg_right (exp_pos _).le)).trans (k i)
  rw [div_le_iff₀ (by positivity)]
  rw [mul_assoc]
  apply le_mul_of_one_le_right p
  rw [mul_add, mul_one, ← exp_add]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  apply Real.one_le_exp
  rw [← neg_le_iff_add_nonneg, neg_le, le_div_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr i.le)]

end Zitter.BoundElectron
