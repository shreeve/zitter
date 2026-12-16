/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenProfiles
import Zitter.ScreenRelative

/-!
# Limits of mass and determinant forcing in the bulk

Fix a fraction x of the log interval. The normalized mass profile
tends to (1-x)^(9/4). Incomplete screening drops out of the limiting
forcing and the nonlinear mass term leaves the ninth power.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable {B : ℕ → ScreenBranch} {x : ℝ}

theorem relative_limit (h : Tendsto (fun i => (B i).T) atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc 0 (B i).T) :
    Tendsto (fun i => (B i).relative (t i)) atTop (𝓝 (1 / criticalNorm)) := by
  have he : Tendsto (fun i => (B i).refM 0) atTop (𝓝 criticalNorm) := by
    simpa only [mul_zero, sub_zero, criticalPower, Real.one_rpow, mul_one] using
      refM_limit h (left_mem_Ico.mpr zero_lt_one)
  have hr : Tendsto (fun i => (B i).relative 0) atTop (𝓝 (1 / criticalNorm)) :=
    (start_limit h).div he critical_norm_pos.ne'
  obtain ⟨C, hc⟩ := relative_change
  have hd : Tendsto (fun i => (B i).relative (t i) - (B i).relative 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
      rw [Real.norm_eq_abs]
      exact hc _ _ (ht i)) ((tendsto_const_nhds (x := C)).div_atTop h)
  simpa only [sub_add_cancel, zero_add] using hd.add hr

theorem mass_shape (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ico 0 1) :
    Tendsto (fun i => (B i).m ((B i).T * x)) atTop (𝓝 (criticalPower (1-x))) := by
  have ht (i) := (B i).point_mem (Ico_subset_Icc_self hx)
  have he := (relative_limit h ht).mul (refM_limit h hx)
  rw [← mul_assoc, div_mul_cancel₀ _ critical_norm_pos.ne', one_mul] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  exact div_mul_cancel₀ _ ((B i).refM_pos (ht i)).ne'

private theorem bounded_times_zero {f g : ℕ → ℝ} {K : ℝ}
    (hf : ∀ i, f i ∈ Icc 0 K) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun i => f i * g i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => K * ‖g i‖) atTop (𝓝 0) by simpa using hg.norm.const_mul K)
  intro i
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf i).1]
  exact mul_le_mul_of_nonneg_right (hf i).2 (norm_nonneg _)

theorem drift_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun i => (B i).driftTerm ((B i).T * x)) atTop (𝓝 0) := by
  have hi := Ioo_subset_Ico_self hx
  have ha := refA_limit h hi
  have hm := refM_limit h hi
  have hz := (mass_shape h hi).mul (ha.sub hm)
  rw [sub_self, mul_zero] at hz
  have hu := ((tendsto_const_nhds (x := (2.25 : ℝ))).div_atTop (w_grows h hi)).mul ha
  rw [zero_mul] at hu
  have hd := bounded_times_zero
    (fun i => (B i).a_range ((B i).point_mem (Ioo_subset_Icc_self hx))) hu
  have he := hz.sub hd
  rw [sub_zero] at he
  refine (bounded_times_zero
    (fun i => (B i).loss_range ((B i).point_open hx)) he).congr' ?_
  filter_upwards with i
  unfold driftTerm
  ring

theorem forcing_limit (h : Tendsto (fun i => (B i).T) atTop atTop) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun i => (B i).forcing ((B i).T * x)) atTop
      (𝓝 (criticalNorm * (1-x)^9)) := by
  have hi := Ioo_subset_Ico_self hx
  have he := (((f_limit h hx).mul ((mass_shape h hi).pow 3)).mul
    (refM_limit h hi)).add (drift_limit h hx)
  have h4 : criticalPower (1-x) ^ 4 = (1-x) ^ 9 := by
    unfold criticalPower
    rw [← Real.rpow_mul_natCast (by linarith [hx.2] : 0 ≤ 1-x),
      show (2.25 : ℝ) * (4 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  rw [show 1 * criticalPower (1-x) ^ 3 * (criticalNorm * criticalPower (1-x)) + 0 =
      criticalNorm * (1-x) ^ 9 by rw [← h4]; ring] at he
  exact he

end ScreenBranch

end Zitter.MassScale
