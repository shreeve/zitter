/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronKernel

/-!
# Elementary logarithmic bounds with no numerical quadrature

Replace 1-r+y*r² by 1-r+y. They differ most near r = 0 where the
numerator suppresses the error. Use 1-r⁴ = (1-r)(1+r+r²+r³) to extract
the logarithm and the exact finite part 25/12.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory

variable {y r : ℝ}

private def tailSum (r : ℝ) := 1+r+r^2+r^3

private def pole (y r : ℝ) := 1 / (1-r+y)

private theorem pole_pos (hy : 0 < y) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < 1-r+y :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) hy

private theorem pole_int (hy : 0 < y) :
    IntervalIntegrable (pole y) volume 0 1 :=
  (continuousOn_const.div (by fun_prop : ContinuousOn (fun r : ℝ => 1-r+y) (Icc 0 1))
    (fun _ hr => (pole_pos hy hr).ne')).intervalIntegrable_of_Icc zero_le_one

private theorem pole_area (hy : 0 < y) :
    (∫ r in Ioo 0 1, pole y r) = log ((1+y)/y) := by
  have d (r : ℝ) (hr : r ∈ Icc 0 1) :
      HasDerivAt (fun t => -log (1-t+y)) (pole y r) r := by
    have h := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).add_const y
    apply (h.log (pole_pos hy hr).ne').neg.congr_deriv
    simp [pole, neg_div]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => d r (by rwa [uIcc_of_le zero_le_one] at hr)) (pole_int hy),
    log_div (by positivity) hy.ne']
  simp only [sub_self, zero_add, sub_zero]
  ring

private theorem tail_int : IntervalIntegrable tailSum volume 0 1 :=
  (by unfold tailSum; fun_prop : Continuous tailSum).intervalIntegrable _ _

private theorem tail_area : (∫ r : ℝ in Ioo 0 1, tailSum r) = 25/12 := by
  have d (r : ℝ) :
      HasDerivAt (fun t => t + t^2/2 + t^3/3 + t^4/4) (tailSum r) r := by
    have h := hasDerivAt_id' r
    apply (((h.add ((h.fun_pow 2).div_const 2)).add
      ((h.fun_pow 3).div_const 3)).add ((h.fun_pow 4).div_const 4)).congr_deriv
    norm_num [tailSum]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r) tail_int]
  norm_num

private theorem estimates (hy : 0 < y) (hr : r ∈ Ioo (0 : ℝ) 1) :
    3*(pole y r - tailSum r) ≤ 3*r^4 / den y r ∧
    (1-2*y)*(3*r^4 / den y r) ≤ 3*((1+4*y)*pole y r - tailSum r) := by
  have t := pole_pos hy (Ioo_subset_Icc_self hr)
  have d := den_pos' hy.le hr
  have a := hr.1
  have b := hr.2
  have e : den y r ≤ 1-r+y := by
    unfold den
    have k : r^2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left k hy.le]
  have g : (1-2*y)*(1-r+y) ≤ den y r := by
    unfold den
    linarith [mul_nonneg hy.le (sq_nonneg (1-r)), sq_nonneg y]
  have s : 0 ≤ tailSum r := by unfold tailSum; positivity
  have u : tailSum r ≤ 4 := by
    have v : r^2 ≤ 1 := by nlinarith
    unfold tailSum
    linarith [mul_le_mul_of_nonneg_right v a.le]
  have f : tailSum r * (1-r+y) = 1-r^4+y*tailSum r := by unfold tailSum; ring
  unfold pole
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) d e)
    field_simp
    linarith [mul_nonneg hy.le s]
  · refine le_trans (b := 3*r^4/(1-r+y)) ?_ ?_
    · rw [← mul_div_assoc, div_le_div_iff₀ d t]
      linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ r^4 by positivity)]
    field_simp
    linarith [mul_le_mul_of_nonneg_left u hy.le]

/-- The small-y logarithm with explicit two-sided errors. The upper
inequality controls the correction from above when y < 1/2. -/
theorem correction_log (hy : 0 < y) :
    3*(log ((1+y)/y) - 25/12) ≤ correction y ∧
    (1-2*y)*correction y ≤ 3*((1+4*y)*log ((1+y)/y) - 25/12) := by
  have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (pole_int hy)
  have j := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp tail_int
  have k := i.const_mul (1+4*y)
  constructor
  · rw [← pole_area hy, ← tail_area, ← integral_sub i j, ← integral_const_mul]
    exact setIntegral_mono_on ((i.sub' j).const_mul 3) (correction_int hy)
      measurableSet_Ioo (fun _ hr => (estimates hy hr).1)
  · rw [← pole_area hy, ← tail_area, ← integral_const_mul (1+4*y), ← integral_sub k j,
      ← integral_const_mul 3, correction, ← integral_const_mul]
    exact setIntegral_mono_on ((correction_int hy).const_mul (1-2*y)) ((k.sub' j).const_mul 3)
      measurableSet_Ioo (fun _ hr => (estimates hy hr).2)

end Zitter.Hadronic
