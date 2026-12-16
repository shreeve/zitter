/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenBranch

/-!
# Bounds and derivatives in logarithmic coordinates

The first moment grows at most linearly in squared momentum.
These estimates apply to both normalizations of RunningGap.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable (b : ScreenBranch) {t x : ℝ}

theorem on_domain (ht : t ∈ Icc 0 b.T) : exp t ∈ Icc 0 (exp b.T) :=
  ⟨(exp_pos _).le, (b.one ht).2⟩

theorem w_cont : ContinuousOn b.w (Icc 0 b.T) :=
  b.law.inverse.comp continuous_exp.continuousOn (fun _ ht => b.on_domain ht)

theorem m_cont : ContinuousOn b.m (Icc 0 b.T) :=
  b.law.mass.comp continuous_exp.continuousOn (fun _ ht => b.on_domain ht)

theorem a_cont : ContinuousOn b.a (Icc 0 b.T) :=
  (b.law.flux.comp continuous_exp.continuousOn
    (fun _ ht => b.on_domain ht)).div continuous_exp.continuousOn (fun _ _ => (exp_pos _).ne')

theorem w_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.w (-b.H (exp t)) t := by
  have hx := one_lt_exp_iff.mpr ht.1
  refine ((b.law.slope _ (b.inside ht) hx.ne').comp t (hasDerivAt_exp t)).congr_deriv ?_
  field_simp

theorem m_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.m (-2.25 * (b.w t - b.H (exp t)) / b.w t ^ 2 * b.a t) t := by
  have hx := one_lt_exp_iff.mpr ht.1
  refine ((b.law.dm _ (b.inside ht) hx.ne').comp t (hasDerivAt_exp t)).congr_deriv ?_
  unfold screenWeight w a
  ring_nf
  field_simp

theorem a_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.a (b.f t * b.m t - b.a t) t := by
  have h := (b.law.dj _ (b.inside ht)).comp t (hasDerivAt_exp t)
  refine (h.fun_div (hasDerivAt_exp t) (exp_pos _).ne').congr_deriv ?_
  simp only [Function.comp_apply, f, m, a]
  field_simp

theorem flux_pos (hx : x ∈ Ioc 0 (exp b.T)) : 0 < b.J x :=
  screen_flux_pos hx.1 (b.law.flux.mono (Icc_subset_Icc_right hx.2))
    (fun y hy => b.law.dj y ⟨hy.1, hy.2.trans_le hx.2⟩)
    (fun _ hy => b.law.positive _ ⟨hy.1.le, hy.2.le.trans hx.2⟩) b.law.ir

theorem low_data : 0.95 ≤ b.M 1 ∧ b.J 1 ≤ b.M 1 := by
  have hc : Icc 0 1 ⊆ Icc 0 (exp b.T) := Icc_subset_Icc_right (one_le_exp b.positive.le)
  have ho : Ioo 0 1 ⊆ Ioo 0 (exp b.T) := Ioo_subset_Ioo_right (one_le_exp b.positive.le)
  obtain ⟨hm, _, _, _, hj⟩ := screen_ir (b.law.mass.mono hc) (b.law.flux.mono hc)
    (fun _ hx => b.law.dm _ (ho hx) hx.2.ne) (fun _ hx => b.law.dj _ (ho hx))
    (fun _ hx => b.law.positive _ (hc hx)) b.law.ir b.law.scale.1 b.law.weak
    (fun _ hx => b.law.screening _ (ho hx))
  exact ⟨hm, hj⟩

theorem a_range (ht : t ∈ Icc 0 b.T) : b.a t ∈ Icc 0 1 := by
  have hx := b.one ht
  have he := exp_pos t
  unfold a
  refine ⟨div_nonneg (b.flux_pos ⟨he, hx.2⟩).le he.le, (div_le_one he).mpr ?_⟩
  have h1 := b.low_data.2.trans b.law.scale.2
  rcases hx.1.eq_or_lt with hh | hh
  · rwa [← hh]
  have hc : Icc 1 (exp t) ⊆ Icc 0 (exp b.T) := Icc_subset_Icc zero_le_one hx.2
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope b.J _ hh (b.law.flux.mono hc)
    (fun y hy => b.law.dj _ ⟨by linarith [hy.1], hy.2.trans_le hx.2⟩)
  have hp : 0 < r := by linarith [hr.1]
  have hv : log r ∈ Icc 0 b.T := ⟨log_nonneg hr.1.le, (log_le_iff_le_exp hp).2
    (hr.2.le.trans hx.2)⟩
  have hm : b.M r ≤ 1 := by simpa [m, exp_log hp] using (b.m_range hv).2
  have he1 : r * b.M r / (r + b.M r ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [h, div_le_iff₀ (by linarith : 0 < exp t - 1)] at he1
  linarith

end ScreenBranch

end Zitter.MassScale
