/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainOrder

/-!
# The one-loop pair density has ordered translation ratios

The density is a positive affine function times the square root of a
decreasing affine function up to the electron pair threshold. Each
factor favors the two middle points of a parallelogram. This proves
the required inequality including shifts across the threshold.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d u v w t : ℝ}

theorem speed_pos (hd : 0 < d) (h : u < d / 4) : 0 < speed d u := by
  rw [speed, Real.sqrt_pos, sub_pos]
  field_simp
  linarith

theorem pair_pos (hd : 0 < d) (hu : u ∈ Ioo (0 : ℝ) (d / 4)) : 0 < pair d u := by
  have a := speed_pos hd hu.2
  have b : 0 < 3 - speed d u ^ 2 :=
    sub_pos.mpr ((pow_le_one₀ a.le (speed_range hd hu.1.le).2).trans_lt (by norm_num))
  unfold pair
  positivity

theorem pair_nonneg (hd : 0 < d) (hu : 0 ≤ u) : 0 ≤ pair d u := by
  obtain ⟨a,b⟩ := speed_range hd hu
  have c : 0 ≤ 3 - speed d u ^ 2 :=
    sub_nonneg.mpr ((pow_le_one₀ a b).trans (by norm_num))
  unfold pair
  positivity

private theorem pair_factored (hd : 0 < d) (hu : u < d / 4) :
    pair d u = speed d u * (1+2/d*u) := by
  have z : 0 < 1 - 4/d*u := by
    rw [sub_pos]
    field_simp
    linarith
  rw [pair, speed, sq_sqrt z.le]
  ring

private theorem middle (a b c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (a+b*c) * (a+b*(c+u+v)) ≤ (a+b*(c+u)) * (a+b*(c+v)) := by
  linear_combination mul_nonneg (sq_nonneg b) (mul_nonneg hu hv)

/-- Translation inequality for every two nonnegative displacements. -/
theorem pair_middle (hd : 0 < d) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pair d w * pair d (w+u+v) ≤ pair d (w+u) * pair d (w+v) := by
  by_cases e : w+u+v < d / 4
  · have a := pair_factored hd (by linarith : w < d / 4)
    have b := pair_factored hd (by linarith : w+u < d / 4)
    have c := pair_factored hd (by linarith : w+v < d / 4)
    have p : speed d w * speed d (w+u+v) ≤ speed d (w+u) * speed d (w+v) := by
      have z (s : ℝ) (hs : s < d / 4) : 0 ≤ 1 - 4/d*s :=
        (Real.sqrt_pos.mp (speed_pos hd hs)).le
      rw [speed,speed,speed,speed,← Real.sqrt_mul (z _ (by linarith)),
        ← Real.sqrt_mul (z _ (by linarith))]
      apply Real.sqrt_le_sqrt
      simpa only [neg_mul,← sub_eq_add_neg] using middle 1 (-(4/d)) w hu hv
    rw [a,b,c,pair_factored hd e,mul_mul_mul_comm,mul_mul_mul_comm (speed d (w+u))]
    exact mul_le_mul p (middle 1 (2/d) w hu hv) (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [(pair_ends hd).2 _ (le_of_not_gt e),mul_zero]
  exact mul_nonneg (pair_nonneg hd (by positivity)) (pair_nonneg hd (by positivity))

/-- Both signs of translation, including the Cauchy numerator t. -/
theorem pair_order (hd : 0 < d) (hu : u ∈ Ioo (0 : ℝ) (d / 4))
    (hv : v ∈ Ioo (0 : ℝ) (d / 4)) (le : u ≤ v) (ht : t ∈ Icc (-u) (1 - v)) :
    pair d (v+t) * t / pair d v ≤ pair d (u+t) * t / pair d u := by
  rw [div_le_div_iff₀ (pair_pos hd hv) (pair_pos hd hu)]
  rcases le_total 0 t with m|m
  · have h := pair_middle hd hu.1.le (sub_nonneg.mpr le) m
    rw [add_sub_cancel] at h
    convert mul_le_mul_of_nonneg_right h m using 1 <;> ring
  have h := pair_middle hd (by linarith [ht.1] : 0 ≤ u+t)
    (sub_nonneg.mpr le) (neg_nonneg.mpr m)
  rw [show u+t+(v-u) = v+t by ring,add_neg_cancel_right,add_neg_cancel_right] at h
  convert mul_le_mul_of_nonpos_right h m using 1 <;> ring

end Cut

end Zitter.BubbleChain
