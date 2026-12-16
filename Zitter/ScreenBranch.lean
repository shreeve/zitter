/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiLimit
import Zitter.ScreenMultiplier

/-!
# Logarithmic coordinates for the nonlinear branch

Bundle the long positive branches of the max kernel for taking limits.
The moment J/x is bounded by one above the reference scale. No
differentiability of the screening slope H is required.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- A branch of the existing one-species model with log hierarchy at least 86. -/
structure ScreenBranch where
  T : ℝ
  W : ℝ → ℝ
  H : ℝ → ℝ
  M : ℝ → ℝ
  J : ℝ → ℝ
  law : RunningGap T W H M J
  long : 86 ≤ T

/-- There are actual nonlinear examples beyond any prescribed hierarchy. -/
theorem screen_branch_exists (L : ℝ) : ∃ b : ScreenBranch, L ≤ b.T := by
  let s := max L 0 + 110
  have hs : 107 ≤ s := by unfold s; linarith [le_max_right L (0 : ℝ)]
  obtain ⟨t, m, j, h, _, h1, _⟩ := (screen_forward hs).1
  have ht : 86 ≤ t := by linarith
  exact ⟨⟨t, _, _, _, _, h, ht⟩, by change L ≤ t; unfold s at h1; linarith [le_max_left L (0 : ℝ)]⟩

namespace ScreenBranch

variable (b : ScreenBranch) {t : ℝ}

/-- Inverse coupling on log squared momentum. -/
def w (t : ℝ) := b.W (exp t)

/-- Mass on log squared momentum. -/
def m (t : ℝ) := b.M (exp t)

/-- Integrated mass divided by squared momentum. -/
def a (t : ℝ) := b.J (exp t) / exp t

/-- Nonlinear factor in the derivative of the moment. -/
def f (t : ℝ) := exp t / (exp t + b.m t ^ 2)

/-- Rescaled deficit from full screening. -/
def loss (t : ℝ) := exp t * (1 - b.H (exp t))

theorem positive : 0 < b.T := by linarith [b.long]

theorem one (ht : t ∈ Icc 0 b.T) : exp t ∈ Icc 1 (exp b.T) :=
  ⟨one_le_exp ht.1, exp_le_exp.mpr ht.2⟩

theorem inside (ht : t ∈ Ioo 0 b.T) : exp t ∈ Ioo 0 (exp b.T) :=
  ⟨exp_pos _, exp_lt_exp.mpr ht.2⟩

theorem w_terminal : b.w b.T ∈ Ioo 4.7 5 := by
  obtain ⟨h1, h2⟩ := (b.law.endpoint b.long).1
  unfold w
  constructor <;> linarith

theorem w_range (ht : t ∈ Icc 0 b.T) :
    4.7 ≤ b.w t ∧ b.T - t - 2 ≤ b.w t ∧ b.w t ≤ b.T - t + 5 := by
  obtain ⟨_, _, p, _⟩ := b.law.path
  have hm : b.w b.T ≤ b.w t :=
    p.order ht (right_mem_Icc.mpr b.positive.le) ht.2
  have h : b.w t ∈ Icc (b.w b.T + (b.T - t) - 6 / exp t) (b.w b.T + (b.T - t)) := p.drift ht
  have h6 : 6 / exp t ≤ 6 := div_le_self (by norm_num) (one_le_exp ht.1)
  have hl := b.w_terminal
  exact ⟨by linarith [hl.1], by linarith [h.1, hl.1], by linarith [h.2, hl.2]⟩

theorem m_range (ht : t ∈ Icc 0 b.T) : b.m t ∈ Ioc 0 1 := by
  have hc : Icc 1 (exp b.T) ⊆ Icc 0 (exp b.T) := Icc_subset_Icc_left zero_le_one
  have hm : AntitoneOn b.M (Icc 1 (exp b.T)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -screenWeight b.W b.H x * b.J x / x ^ 2) (convex_Icc _ _) (b.law.mass.mono hc)
    · rw [interior_Icc]
      exact fun x hx => (b.law.dm x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne').hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have he : x ∈ Ioo 0 (exp b.T) := ⟨by linarith [hx.1], hx.2⟩
      have hj := screen_flux_pos he.1 (b.law.flux.mono (Icc_subset_Icc_right he.2.le))
        (fun y hy => b.law.dj y ⟨hy.1, hy.2.trans he.2⟩)
        (fun y hy => b.law.positive _ ⟨hy.1.le, hy.2.le.trans he.2.le⟩) b.law.ir
      have hi := (screen_weight_range (b.law.band x (Ioo_subset_Icc_self he))
        (b.law.screening x he)).1
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
  exact ⟨b.law.positive _ (hc (b.one ht)), (hm (left_mem_Icc.mpr (one_le_exp b.positive.le))
    (b.one ht) (b.one ht).1).trans b.law.scale.2⟩

theorem f_range (ht : t ∈ Icc 0 b.T) : b.f t ∈ Icc 0 1 ∧ 1 - b.f t ≤ 1 / exp t := by
  obtain ⟨hm, hl⟩ := b.m_range ht
  have hs : b.m t ^ 2 ≤ 1 := by nlinarith
  unfold f
  have he := exp_pos t
  refine ⟨⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩, ?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hs he.le]

theorem loss_range (ht : t ∈ Ioo 0 b.T) : b.loss t ∈ Icc 0 6 := by
  have he := exp_pos t
  have hv := b.law.tail (exp t) ⟨one_lt_exp_iff.mpr ht.1, exp_lt_exp.mpr ht.2⟩
  unfold loss
  refine ⟨mul_nonneg he.le (sub_nonneg.mpr (b.law.screening _ (b.inside ht)).2), ?_⟩
  field_simp at hv
  linarith

end ScreenBranch

end Zitter.MassScale
