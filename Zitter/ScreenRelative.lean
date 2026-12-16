/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenCorrection

/-!
# The relative amplitude is nearly constant

Use the weighted determinant and a polynomial bound for the reciprocal
of the reference mass. The derivative has an integrable envelope
independent of the total log hierarchy, times 1/T.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

private theorem decay_bound {t : ℝ} (ht : 0 ≤ t) :
    (t + 2) ^ 8 / exp t ≤ 31000000 * exp (-(t / 2)) := by
  rw [div_le_iff₀ (exp_pos t), mul_assoc, ← exp_add, show -(t / 2) + t = t / 2 by ring]
  have h := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ (t + 2) / 2) 8
  rw [show (t + 2) / 2 = t / 2 + 1 by ring, exp_add] at h
  norm_num [Nat.factorial] at h
  linarith only [h, mul_lt_mul_of_pos_left exp_one_lt_three (exp_pos (t / 2)), exp_pos (t / 2)]

variable (b : ScreenBranch) {t K : ℝ}

private theorem bracket_bound (ht : t ∈ Ioo 0 b.T) (hk : 1 ≤ K)
    (hs : ∀ x ∈ Icc 0 b.T,
      b.refA x ≤ K ∧ b.refM x ≤ K ∧ 1 / b.refM x ≤ K * (x + 2) ^ 3) :
    |(1 - b.H (exp t) / b.w t) * b.det t - b.loss t * b.m t * b.refA t| ≤
      20 * K * (t + 2) := by
  have h := Ioo_subset_Icc_self ht
  have h1 := b.w_floor h
  have hw := b.w_pos h
  have hh := b.law.screening _ (b.inside ht)
  have hv : |1 - b.H (exp t) / b.w t| ≤ 1 := by
    have h2 := (div_le_one hw).mpr (show b.H (exp t) ≤ b.w t by linarith [hh.2])
    exact abs_le.mpr ⟨by linarith, by linarith [div_nonneg hh.1 hw.le]⟩
  have h3 := b.loss_range ht
  have hm := b.m_range h
  have h4 : b.loss t * b.m t * b.refA t ≤ 6 * K :=
    mul_le_mul ((mul_le_of_le_one_right h3.1 hm.2).trans h3.2) (hs _ h).1
      (b.refA_pos h).le (by norm_num)
  have hx := mul_le_mul hv (b.det_le h hk hs) (abs_nonneg _) zero_le_one
  have hy := mul_nonneg (mul_nonneg h3.1 hm.1.le) (b.refA_pos h).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hy]
  nlinarith [ht.1]

private theorem relative_bound (ht : t ∈ Ioo 0 b.T) (hk : 1 ≤ K)
    (hs : ∀ x ∈ Icc 0 b.T,
      b.refA x ≤ K ∧ b.refM x ≤ K ∧ 1 / b.refM x ≤ K * (x + 2) ^ 3) :
    |deriv b.relative t| ≤ (45 * K ^ 3 * 31000000 / b.T) * exp (-(t / 2)) := by
  have h := Ioo_subset_Icc_self ht
  have hp := b.positive
  have hw := b.w_pos h
  have hm := b.refM_pos h
  have ht0 := ht.1
  have hk0 : 0 < K := by linarith
  let B := (1 - b.H (exp t) / b.w t) * b.det t - b.loss t * b.m t * b.refA t
  have he : |B| ≤ 20 * K * (t + 2) := b.bracket_bound ht hk hs
  calc
    _ = 2.25 / exp t / b.T * (b.T / b.w t) * (1 / b.refM t) ^ 2 * |B| := by
      rw [(b.relative_deriv ht).deriv, abs_mul, abs_of_pos (by positivity)]
      unfold B
      field_simp
    _ ≤ 2.25 / exp t / b.T * (t + 2) * (K * (t + 2) ^ 3) ^ 2 * (20 * K * (t + 2)) := by
      gcongr
      · exact b.ratio_bound h
      · exact (hs _ h).2.2
    _ = (45 * K ^ 3 / b.T) * ((t + 2) ^ 8 / exp t) := by ring
    _ ≤ (45 * K ^ 3 / b.T) * (31000000 * exp (-(t / 2))) :=
      mul_le_mul_of_nonneg_left (decay_bound ht0.le) (by positivity)
    _ = _ := by ring

private theorem decay_integral {u : ℝ → ℝ} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (cu : ContinuousOn u (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt u (deriv u t) t)
    (hb : ∀ t ∈ Ioo 0 s, |deriv u t| ≤ c * exp (-(t / 2))) :
    |u s - u 0| ≤ 2 * c := by
  have hm (t : ℝ) : HasDerivAt (fun x => 2 * c * exp (-(x / 2)))
      (-(c * exp (-(t / 2)))) t := by
    refine (((((hasDerivAt_id' t).div_const 2).neg).exp).const_mul (2 * c)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have ce : Continuous (fun x => 2 * c * exp (-(x / 2))) := by fun_prop
  have h1 : AntitoneOn (fun x => u x + 2 * c * exp (-(x / 2))) (Icc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => deriv u t + -(c * exp (-(t / 2)))) (convex_Icc _ _)
      (cu.add ce.continuousOn)
    · rw [interior_Icc]
      exact fun t ht => ((hd t ht).add (hm t)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => by linarith [(abs_le.mp (hb t ht)).2]
  have h2 : MonotoneOn (fun x => u x - 2 * c * exp (-(x / 2))) (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => deriv u t - -(c * exp (-(t / 2)))) (convex_Icc _ _)
      (cu.sub ce.continuousOn)
    · rw [interior_Icc]
      exact fun t ht => ((hd t ht).sub (hm t)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => by linarith [(abs_le.mp (hb t ht)).1]
  have hp := h1 (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hq := h2 (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [zero_div, neg_zero, exp_zero, mul_one] at hp hq
  exact abs_le.mpr (by constructor <;> linarith [mul_nonneg hc (exp_pos (-(s / 2))).le])

theorem relative_change : ∃ C : ℝ, ∀ b : ScreenBranch, ∀ t ∈ Icc 0 b.T,
    |b.relative t - b.relative 0| ≤ C / b.T := by
  obtain ⟨K, hk, hs⟩ := ref_bounds
  refine ⟨2 * (45 * K ^ 3 * 31000000), fun b t ht => ?_⟩
  have hp := b.positive
  have hk0 : 0 < K := by linarith
  have ho : Ioo 0 t ⊆ Ioo 0 b.T := Ioo_subset_Ioo_right ht.2
  rw [mul_div_assoc]
  apply decay_integral ht.1 (by positivity) (b.relative_cont.mono (Icc_subset_Icc_right ht.2))
  · exact fun x hx => (b.relative_deriv (ho hx)).differentiableAt.hasDerivAt
  · exact fun x hx => b.relative_bound (ho hx) hk (hs b)

end ScreenBranch

end Zitter.MassScale
