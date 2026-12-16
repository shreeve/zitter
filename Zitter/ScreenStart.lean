/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenData

/-!
# The two infrared normalizations agree in the long hierarchy limit

The derivative estimate below x = 1 retains its dependence on W(1).
The comparison therefore applies even when neither normalization
is an exact equality.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable (b : ScreenBranch)

private theorem low_controls :
    AntitoneOn b.M (Icc 0 1) ∧ AntitoneOn b.W (Icc 0 1) := by
  have hc : Icc 0 1 ⊆ Icc 0 (exp b.T) := Icc_subset_Icc_right (one_le_exp b.positive.le)
  have ho : Ioo 0 1 ⊆ Ioo 0 (exp b.T) := Ioo_subset_Ioo_right (one_le_exp b.positive.le)
  constructor
  · apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -screenWeight b.W b.H x * b.J x / x ^ 2)
      (convex_Icc _ _) (b.law.mass.mono hc)
    · rw [interior_Icc]
      exact fun x hx => (b.law.dm x (ho hx) hx.2.ne).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hj := b.flux_pos (Ioo_subset_Ioc_self (ho hx))
      have hi := (screen_weight_range (b.law.band x (Ioo_subset_Icc_self (ho hx)))
        (b.law.screening _ (ho hx))).1
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
  · apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -b.H x / x) (convex_Icc _ _) (b.law.inverse.mono hc)
    · rw [interior_Icc]
      exact fun x hx => (b.law.slope x (ho hx) hx.2.ne).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (b.law.screening _ (ho hx)).1) hx.1.le

private theorem low_moment {x : ℝ} (hx : x ∈ Ioo 0 1) : b.J x ≤ 2 * x ^ 2 := by
  have ht := hx.2.trans_le (one_le_exp b.positive.le)
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope b.J _ hx.1
    (b.law.flux.mono (Icc_subset_Icc_right ht.le))
    (fun y hy => b.law.dj y ⟨hy.1, hy.2.trans ht⟩)
  rw [b.law.ir, sub_zero, sub_zero] at h
  have hp := hr.1
  have h1 := hr.2.trans hx.2
  have hm : 0.95 ≤ b.M r := b.low_data.1.trans
    (b.low_controls.1 ⟨hp.le, h1.le⟩ (right_mem_Icc.mpr zero_le_one) h1.le)
  have h2 : b.M r / (r + b.M r ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  rw [← mul_div_assoc, h, div_le_iff₀ hx.1] at h3
  nlinarith [mul_le_mul_of_nonneg_right hr.2.le hx.1.le]

theorem initial_drop : b.M 0 - b.m 0 ≤ 4.5 / b.w 0 := by
  have he := one_le_exp b.positive.le
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope b.M _ zero_lt_one
    (b.law.mass.mono (Icc_subset_Icc_right he))
    (fun x hx => b.law.dm x ⟨hx.1, hx.2.trans_le he⟩ hx.2.ne)
  rw [sub_zero, div_one, neg_mul, neg_div] at h
  have hp := hr.1
  have hw := b.law.weak r (Ioo_subset_Icc_self hr)
  have h1 := b.law.weak 1 (right_mem_Icc.mpr zero_le_one)
  have hv := b.low_controls.2 (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2.le
  have hs := screen_weight_range (by linarith : 1 ≤ b.W r)
    (b.law.screening r ⟨hr.1, hr.2.trans_le he⟩)
  have h2 := hs.2.trans (div_le_div_of_nonneg_left (by norm_num)
    (by linarith : 0 < b.W 1) hv)
  have h3 : screenWeight b.W b.H r * b.J r / r ^ 2 ≤ 4.5 / b.W 1 := by
    rw [div_le_iff₀ (by positivity), show 4.5 / b.W 1 = 2 * (2.25 / b.W 1) by ring]
    linarith only [mul_le_mul_of_nonneg_left (b.low_moment hr) hs.1,
      mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  rw [m, w, exp_zero]
  linarith only [h, h3]

theorem start_bound : 1 - 4.5 / b.w 0 ≤ b.m 0 := by
  linarith only [b.initial_drop, b.law.scale.1]

end ScreenBranch

end Zitter.MassScale
