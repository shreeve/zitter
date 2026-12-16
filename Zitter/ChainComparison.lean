/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainCutoff

/-!
# Comparing the summed cutoff response with uncut coefficients

Compare using the same magnetic integrand at all orders. The missing
piece of the first six terms is bounded independently of the cutoff
when T ≥ 24. The geometric tail is bounded by the seventh and eighth
terms while T ≤ 400.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {α T t : ℝ}

private theorem remainder_id (n : ℕ) (h : factor S α t < 1) :
    geometric S α t = block S α n t + termAt S α n t / (1-factor S α t) := by
  have r := geom_sum_mul_neg (factor S α t) n
  have g := sub_pos.mpr h
  unfold geometric block termAt
  rw [← Finset.mul_sum]
  field_simp
  linear_combination -α * r

private theorem poly_bound {y : ℝ} (h : 0 ≤ y) :
    (∑ j ∈ Finset.range 6, y^j) ≤ exp (5*y) := by
  refine le_trans (b := (y+1)^5) ?_ ?_
  · norm_num [Finset.sum_range_succ]
    linarith only [h, sq_nonneg y, pow_nonneg h 3, pow_nonneg h 4]
  rw [show exp (5*y) = exp y ^ 5 by rw [← exp_natCast_mul]; norm_num]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

private theorem small_exp : exp (-45.6) ≤ 2 / 10^20 := by
  have l : (2.71828:ℝ) ^ 45 ≤ exp 45 := by
    rw [show exp 45 = exp 1 ^ 45 by simp]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have j : 1.6 ≤ exp 0.6 := by linarith [add_one_le_exp 0.6]
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num),
    show (45.6:ℝ) = 45 + 0.6 by norm_num, exp_add]
  exact le_trans (by norm_num) (mul_le_mul l j (by norm_num) (exp_pos _).le)

private def loss (t : ℝ) := 5 / 10^23 * (t^0 * exp (-0.08*t))

private theorem high (hα : 0 < α) (ha : α / π ≤ 1 / 400)
    (hg : S.count * α / (3 * π) ≤ 1 / 430) (ht : 24 ≤ t) :
    block S α 6 t ≤ loss t := by
  have p : 0 < t := by linarith
  have b := factor_bound S hα p
  have v : factor S α t ≤ (1/430)*t := b.2.trans (mul_le_mul_of_nonneg_right hg p.le)
  have e : -2*t + 5*factor S α t ≤ -45.6 + -0.08*t := by linarith
  unfold block termAt
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (poly_bound b.1) (by positivity)) ?_
  rw [mul_assoc, ← exp_add]
  have g := exp_le_exp.mpr e
  rw [exp_add (-45.6)] at g
  refine le_trans (mul_le_mul ha (g.trans (mul_le_mul_of_nonneg_right
    small_exp (exp_pos _).le)) (exp_pos _).le (by norm_num)) ?_
  unfold loss
  exact le_of_eq (by ring)

theorem cutoff_safe (hg : S.count * α / (3 * π) ≤ 1 / 430)
    (hT : T ∈ Icc (24 : ℝ) 400) :
    S.count * α / (3 * π) * T < 1 := by
  exact lt_of_le_of_lt
    (mul_le_mul hg hT.2 (by linarith [hT.1]) (by norm_num)) (by norm_num)

private theorem comparison (hα : 0 < α) (ha : α / π ≤ 1 / 400)
    (hg : S.count * α / (3 * π) ≤ 1 / 430) (hT : T ∈ Icc (24 : ℝ) 400) (ht : 0 < t) :
    (Iio T).indicator (geometric S α) t ∈ Icc
      (block S α 6 t - loss t) (block S α 7 t + 15*termAt S α 7 t) := by
  by_cases h : t < T
  · have few := (factor_bound S hα ht).2.trans
      (mul_le_mul hg (h.le.trans hT.2) ht.le (by norm_num))
    have k : factor S α t < 1 := by linarith
    rw [indicator_of_mem (show t ∈ Iio T from h)]
    constructor
    · rw [remainder_id S 6 k]
      exact le_trans (sub_le_self _ (by unfold loss; positivity))
        (le_add_of_nonneg_right (div_nonneg (termAt_nonneg S hα 6 ht) (sub_pos.mpr k).le))
    rw [remainder_id S 7 k]
    gcongr
    rw [div_le_iff₀ (sub_pos.mpr k)]
    linarith only [mul_le_mul_of_nonneg_right few (termAt_nonneg S hα 7 ht),
      termAt_nonneg S hα 7 ht]
  rw [indicator_of_notMem (show t ∉ Iio T from h)]
  exact ⟨sub_nonpos.mpr (high S hα ha hg (hT.1.trans (le_of_not_gt h))),
    add_nonneg (Finset.sum_nonneg fun i _ => termAt_nonneg S hα i ht)
      (mul_nonneg (by norm_num) (termAt_nonneg S hα 7 ht))⟩

/-- This comparison uses a finite-cutoff exact resummation on the left
and coefficients integrated over the whole axis on the right. -/
theorem cutoff_comparison (hα : 0 < α) (ha : α / π ≤ 1 / 400)
    (hg : S.count * α / (3 * π) ≤ 1 / 430) (hT : T ∈ Icc (24 : ℝ) 400) :
    (∫ t in Ioo 0 T, geometric S α t) ∈ Icc
      ((∑ j ∈ Finset.range 6, contribution S α j) - 6.25/10^22)
      ((∑ j ∈ Finset.range 7, contribution S α j) + 15 * contribution S α 7) := by
  have f : IntegrableOn ((Iio T).indicator (geometric S α)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
      inter_comm, Ioi_inter_Iio]
    exact geometric_int S hα (cutoff_safe S hg hT)
  have u := block_integral S α 6
  have v := block_integral S α 7
  have w := termAt_integral S α 7
  have j : IntegrableOn loss (Ioi 0) :=
    (gamma_int (by norm_num : (0:ℝ) < 0.08) 0).const_mul _
  have a : (∫ t in Ioi 0, loss t) = 6.25/10^22 := by
    unfold loss
    rw [integral_const_mul, gamma_area (by norm_num : (0:ℝ) < 0.08)]
    norm_num
  rw [← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio, ← u.2, ← v.2, ← w.2,
    ← a, ← integral_const_mul, ← integral_sub u.1 j, ← integral_add v.1 (w.1.const_mul 15)]
  exact ⟨setIntegral_mono_on (u.1.sub j) f measurableSet_Ioi
    (fun _ ht => (comparison S hα ha hg hT ht).1),
    setIntegral_mono_on f (v.1.add (w.1.const_mul 15)) measurableSet_Ioi
    (fun _ ht => (comparison S hα ha hg hT ht).2)⟩

end Zitter.BubbleChain
