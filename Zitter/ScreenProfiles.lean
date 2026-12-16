/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenStart
import Zitter.ScreenReference

/-!
# A common reference profile throughout the bulk

For any sequence of branches with increasing hierarchy, evaluate
the two normalized linear components at a fixed fraction of the
total log interval below the ultraviolet endpoint.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

theorem point_mem (b : ScreenBranch) {x : ℝ} (hx : x ∈ Icc 0 1) :
    b.T * x ∈ Icc 0 b.T :=
  ⟨mul_nonneg b.positive.le hx.1, mul_le_of_le_one_right b.positive.le hx.2⟩

theorem point_open (b : ScreenBranch) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    b.T * x ∈ Ioo 0 b.T :=
  ⟨mul_pos b.positive hx.1, mul_lt_of_lt_one_right b.positive hx.2⟩

variable {B : ℕ → ScreenBranch} {x : ℝ}

theorem w_grows (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ico 0 1) :
    Tendsto (fun i => (B i).w ((B i).T * x)) atTop atTop := by
  have hl := h.atTop_mul_const (by linarith [hx.2] : 0 < 1 - x)
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right _ (-2) hl)
  intro i
  have he := (B i).w_range ((B i).point_mem (Ico_subset_Icc_self hx))
  linarith [he.2.1]

theorem w_fraction (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Icc 0 1) :
    Tendsto (fun i => (B i).w ((B i).T * x) / (B i).T) atTop (𝓝 (1-x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop h)
  intro i
  have he := (B i).w_range ((B i).point_mem hx)
  have hp := (B i).positive
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith [he.2.1, he.2.2]

theorem ref_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ico 0 1)
    {g : ℝ → ℝ} (hg : Tendsto (fun w => g w / criticalPower w) atTop (𝓝 criticalNorm)) :
    Tendsto (fun i => g ((B i).w ((B i).T * x)) / criticalPower (B i).T)
      atTop (𝓝 (criticalNorm * criticalPower (1-x))) := by
  have hr := (w_fraction h (Ico_subset_Icc_self hx)).rpow_const
    (p := (2.25 : ℝ)) (Or.inr (by norm_num))
  refine ((hg.comp (w_grows h hx)).mul hr).congr' (Eventually.of_forall fun i => ?_)
  have hw := (B i).w_pos ((B i).point_mem (Ico_subset_Icc_self hx))
  have hp := (B i).positive
  simp only [Function.comp_apply, criticalPower, Real.div_rpow hw.le hp.le]
  field_simp

theorem refM_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ico 0 1) :
    Tendsto (fun i => (B i).refM ((B i).T * x)) atTop
      (𝓝 (criticalNorm * criticalPower (1-x))) :=
  ref_limit h hx critical_mass_limit

theorem refA_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ico 0 1) :
    Tendsto (fun i => (B i).refA ((B i).T * x)) atTop
      (𝓝 (criticalNorm * criticalPower (1-x))) :=
  ref_limit h hx critical_moment_limit

theorem start_limit (h : Tendsto (fun i => (B i).T) atTop atTop) :
    Tendsto (fun i => (B i).m 0) atTop (𝓝 1) := by
  have hw : Tendsto (fun i => (B i).w 0) atTop atTop := by
    simpa only [mul_zero] using w_grows h (left_mem_Ico.mpr zero_lt_one)
  have hl := ((tendsto_const_nhds (x := (4.5 : ℝ))).div_atTop hw).const_sub 1
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun i => (B i).start_bound)
    (fun i => ((B i).m_range (left_mem_Icc.mpr (B i).positive.le)).2)

theorem f_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun i => (B i).f ((B i).T * x)) atTop (𝓝 1) := by
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (Real.tendsto_exp_atTop.comp (h.atTop_mul_const hx.1))).const_sub 1
  rw [sub_zero] at hl
  have he (i : ℕ) := (B i).f_range ((B i).point_mem (Ioo_subset_Icc_self hx))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun i => by simpa only [Function.comp_apply] using sub_le_comm.mp (he i).2)
    (fun i => (he i).1.2)

end ScreenBranch

end Zitter.MassScale
