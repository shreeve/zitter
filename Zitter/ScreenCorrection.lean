/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenWronskian

/-!
# Uniform control of the determinant and the forcing

The scaled determinant grows at most linearly in time. The forcing
has a bound independent of both the branch and the total duration.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable (b : ScreenBranch) {t K : ℝ}

private theorem product_bound {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 K) :
    x * y ∈ Icc 0 K :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem det_initial (ha : b.refA 0 ≤ K) (hm : b.refM 0 ≤ K) : |b.det 0| ≤ K := by
  have h := left_mem_Icc.mpr b.positive.le
  have h1 := product_bound (Ioc_subset_Icc_self (b.m_range h)) ⟨(b.refA_pos h).le, ha⟩
  have h2 := product_bound (b.a_range h) ⟨(b.refM_pos h).le, hm⟩
  unfold det
  rw [exp_zero, one_mul]
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h2.1, h1.2]⟩

theorem forcing_le (ht : t ∈ Ioo 0 b.T) (ha : b.refA t ≤ K) (hm : b.refM t ≤ K) :
    |b.forcing t| ≤ 13 * K := by
  have h := Ioo_subset_Icc_self ht
  have hk := (b.refA_pos h).le.trans ha
  have hx : b.m t ∈ Icc 0 1 := Ioc_subset_Icc_self (b.m_range h)
  have hv : b.m t ^ 3 ∈ Icc 0 1 :=
    ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have h1 := product_bound hx ⟨(b.refA_pos h).le, ha⟩
  have h2 := product_bound hx ⟨(b.refM_pos h).le, hm⟩
  have h3 := product_bound (product_bound (b.f_range h).1 hv) ⟨(b.refM_pos h).le, hm⟩
  have hd : 2.25 / b.w t ∈ Icc 0 1 := by
    have hw := b.w_pos h
    exact ⟨by positivity, (div_le_one hw).mpr (by linarith [b.w_floor h])⟩
  have h4 := product_bound (product_bound hd (b.a_range h)) ⟨(b.refA_pos h).le, ha⟩
  have h5 : |b.driftTerm t| ≤ 12 * K := by
    have hl := b.loss_range ht
    unfold driftTerm
    rw [abs_mul, abs_of_nonneg hl.1]
    have hz : |b.m t * (b.refA t - b.refM t) - 2.25 / b.w t * b.a t * b.refA t| ≤ 2 * K :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2, h4.2], by linarith [h1.2, h2.1, h4.1]⟩
    exact (mul_le_mul hl.2 hz (abs_nonneg _) (by norm_num)).trans (by linarith)
  unfold forcing
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h3.1]; linarith [h3.2])

theorem det_le (ht : t ∈ Icc 0 b.T) (hk : 1 ≤ K)
    (hs : ∀ x ∈ Icc 0 b.T,
      b.refA x ≤ K ∧ b.refM x ≤ K ∧ 1 / b.refM x ≤ K * (x + 2) ^ 3) :
    |b.det t| ≤ 14 * K * (t + 1) := by
  have h0 := hs 0 (left_mem_Icc.mpr b.positive.le)
  have hi := b.det_initial h0.1 h0.2.1
  rcases ht.1.eq_or_lt with rfl | hp
  · linarith
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope b.det b.forcing hp
    (b.det_cont.mono (Icc_subset_Icc_right ht.2))
    (fun y hy => b.det_deriv ⟨hy.1, hy.2.trans_le ht.2⟩)
  rw [sub_zero, eq_div_iff hp.ne'] at he
  have hv : x ∈ Ioo 0 b.T := ⟨hx.1, hx.2.trans_le ht.2⟩
  obtain ⟨ha, hm, _⟩ := hs x (Ioo_subset_Icc_self hv)
  have hu := mul_le_mul_of_nonneg_right (b.forcing_le hv ha hm) hp.le
  rw [show |b.forcing x| * t = |b.forcing x * t| by rw [abs_mul, abs_of_pos hp], he] at hu
  exact (abs_le.mpr ⟨by nlinarith [(abs_le.mp hu).1, (abs_le.mp hi).1],
    by nlinarith [(abs_le.mp hu).2, (abs_le.mp hi).2]⟩)

end ScreenBranch

end Zitter.MassScale
