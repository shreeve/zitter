/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPole

/-!
# Summing exactly below a spacelike cutoff

The cutoff T is in the logarithmic magnetic coordinate. For positive
coupling with gT < 1, geometric summation commutes with the magnetic
integral. Without a cutoff the terms instead grow without bound.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {α T t : ℝ}

/-- Density for exactly n bubbles, including the magnetic integration weight. -/
def termAt (α : ℝ) (n : ℕ) (t : ℝ) := α/π * exp (-2*t) * factor S α t ^ n

/-- Density for the first k loop orders in the chain. -/
def block (α : ℝ) (k : ℕ) (t : ℝ) := ∑ n ∈ Finset.range k, termAt S α n t

theorem factor_bound (hα : 0 < α) (ht : 0 < t) :
    factor S α t ∈ Icc 0 (S.count * α / (3 * π) * t) := by
  have q := count_pos S
  have z := (mean_bounds S ht).1
  exact ⟨mul_nonneg (by positivity) z.1, mul_le_mul_of_nonneg_left z.2 (by positivity)⟩

theorem termAt_nonneg (hα : 0 < α) (n : ℕ) (ht : 0 < t) : 0 ≤ termAt S α n t :=
  mul_nonneg (by positivity) (pow_nonneg (factor_bound S hα ht).1 _)

theorem termAt_integral (α : ℝ) (n : ℕ) :
    IntegrableOn (termAt S α n) (Ioi 0) ∧
    (∫ t in Ioi 0, termAt S α n t) = contribution S α n := by
  have e : termAt S α n = fun t => α/π * (S.count * α / (3 * π))^n *
      (curve S t ^ n * exp (-2*t)) := by
    funext x
    unfold termAt factor
    rw [mul_pow]
    ring
  rw [e, integral_const_mul]
  exact ⟨(moment_int S n).const_mul _, rfl⟩

theorem block_integral (α : ℝ) (k : ℕ) :
    IntegrableOn (block S α k) (Ioi 0) ∧
    (∫ t in Ioi 0, block S α k t) = ∑ n ∈ Finset.range k, contribution S α n := by
  unfold block
  refine ⟨integrable_finsetSum _ (fun n _ => (termAt_integral S α n).1), ?_⟩
  rw [integral_finsetSum _ (fun n _ => (termAt_integral S α n).1)]
  exact Finset.sum_congr rfl (fun n _ => (termAt_integral S α n).2)

theorem factor_below (hα : 0 < α) (hT : S.count * α / (3 * π) * T < 1)
    (ht : t ∈ Ioo 0 T) : factor S α t < 1 := by
  have z := count_pos S
  exact (factor_bound S hα ht.1).2.trans_lt
    ((mul_le_mul_of_nonneg_left ht.2.le (by positivity)).trans_lt hT)

theorem geometric_int (hα : 0 < α) (hT : S.count * α / (3 * π) * T < 1) :
    IntegrableOn (geometric S α) (Ioo 0 T) := by
  have a := count_pos S
  have c : ContinuousOn (geometric S α) (Ioo 0 T) := by
    have b : ContinuousOn (factor S α) (Ioo 0 T) :=
      continuousOn_const.mul ((curve_cont S).mono Ioo_subset_Ioi_self)
    have u : ContinuousOn (fun t : ℝ => α/π * exp (-2*t)) (Ioo 0 T) := by fun_prop
    exact u.div (continuousOn_const.sub b)
      (fun _ ht => (sub_pos.mpr (factor_below S hα hT ht)).ne')
  refine (integrableOn_const (C := α/π / (1 - S.count * α / (3 * π) * T))
    (s := Ioo 0 T) (by simp)).mono' (c.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := sub_pos.mpr (factor_below S hα hT hx)
  rw [geometric, Real.norm_of_nonneg (by positivity)]
  refine div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith [hx.1]))) (sub_pos.mpr hT) ?_
  exact sub_le_sub_left ((factor_bound S hα hx.1).2.trans
    (mul_le_mul_of_nonneg_left hx.2.le (by positivity))) _

/-- The geometric expression is the convergent sum of the cutoff
integrals, each with the same cutoff, for any masses in our class. -/
theorem cutoff_series (hα : 0 < α) (hT : S.count * α / (3 * π) * T < 1) :
    HasSum (fun n => ∫ t in Ioo 0 T, termAt S α n t) (∫ t in Ioo 0 T, geometric S α t) := by
  have s (x : ℝ) (hx : x ∈ Ioo 0 T) :
      HasSum (fun n => termAt S α n x) (geometric S α x) := by
    rw [geometric, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (factor_bound S hα hx.1).1
      (factor_below S hα hT hx)).mul_left _
  refine hasSum_integral_of_dominated_convergence (termAt S α)
    (fun n => ((termAt_integral S α n).1.mono_set Ioo_subset_Ioi_self).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (Real.norm_of_nonneg (termAt_nonneg S hα n hx.1)).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (s x hx).summable
  · refine (geometric_int S hα hT).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (s x hx).tsum_eq.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact s x hx

end Zitter.BubbleChain
