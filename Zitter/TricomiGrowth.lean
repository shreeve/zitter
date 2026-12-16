/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiScale
import Zitter.TricomiMode

/-!
# Power law of the saturated linear pair

Both components are asymptotic to Γ(p) w^(9/4). A positive lower
bound after dividing by this power also holds down to w = 4.5.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {w : ℝ}

private theorem common_limit :
    Tendsto (fun w => w ^ screenIndex * tricomi screenIndex (screenIndex + 1.5) w)
      atTop (𝓝 criticalNorm) :=
  tricomi_scale screen_index.1 (by linarith [screen_index.1])

theorem critical_moment_limit :
    Tendsto (fun w => criticalMoment w / criticalPower w) atTop (𝓝 criticalNorm) := by
  have he := tricomi_scale_next screen_index.1 (show 0 ≤ screenIndex + 1.5 by
    linarith [screen_index.1])
  have hv : Tendsto (fun w : ℝ => 1 - (screenIndex + 2.5) / w) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := screenIndex + 2.5)).div_atTop
      (tendsto_id (α := ℝ))).const_sub 1
  have h := (hv.mul common_limit).add he
  rw [one_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  unfold criticalMoment criticalPower screenG
  have h1 : w ^ (screenIndex + 1.25) =
      w ^ screenIndex * w ^ (2.25 : ℝ) / w := by
    rw [← Real.rpow_add hw, ← Real.rpow_sub_one hw.ne']
    ring_nf
  rw [h1]
  field_simp

theorem critical_mass_limit :
    Tendsto (fun w => criticalMass w / criticalPower w) atTop (𝓝 criticalNorm) := by
  have hv : Tendsto (fun w : ℝ => 1 - 2.25 / w) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (2.25 : ℝ))).div_atTop
      (tendsto_id (α := ℝ))).const_sub 1
  have h := (hv.mul critical_moment_limit).sub
    (((common_limit.div_atTop tendsto_id).div_atTop tendsto_id).const_mul 0.5625)
  rw [one_mul, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  dsimp only [id]
  unfold criticalMoment criticalPower criticalMass screenB
  have h1 : w ^ (screenIndex + 1.25) =
      w ^ screenIndex * w ^ (2.25 : ℝ) / w := by
    rw [← Real.rpow_add hw, ← Real.rpow_sub_one hw.ne']
    ring_nf
  have h2 : w ^ (screenIndex + 0.25) = w ^ (screenIndex + 1.25) / w := by
    rw [← Real.rpow_sub_one hw.ne']
    ring_nf
  rw [h2, h1]
  field_simp
  ring

private theorem positive_bound {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici 4.5)) (hl : Tendsto g atTop (𝓝 a)) :
    ∃ K, ∀ w, 4.5 ≤ w → g w ≤ K := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (show a < a + 1 by linarith)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (4.5 : ℝ)) (b := L)).bddAbove_image
    (hg.mono Icc_subset_Ici_self)
  refine ⟨max C (a+1), fun w hw => ?_⟩
  rcases le_total w L with h | h
  · exact (hC (mem_image_of_mem g ⟨hw,h⟩)).trans (le_max_left _ _)
  · exact (hL w h).le.trans (le_max_right _ _)

theorem critical_growth :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℝ, 4.5 ≤ w →
      criticalMoment w / criticalPower w ≤ K ∧
      criticalMass w / criticalPower w ≤ K ∧ criticalPower w / criticalMass w ≤ K := by
  have hv (w : ℝ) (hw : w ∈ Ici (4.5 : ℝ)) : 0 < w := lt_of_lt_of_le (by norm_num) hw
  have ca : ContinuousOn criticalMoment (Ici 4.5) := fun w hw =>
    (critical_moment_deriv (hv w hw)).continuousAt.continuousWithinAt
  have cm : ContinuousOn criticalMass (Ici 4.5) := fun w hw =>
    (critical_mass_deriv (hv w hw)).continuousAt.continuousWithinAt
  have cp : ContinuousOn criticalPower (Ici 4.5) := by
    unfold criticalPower
    fun_prop
  have hcp (w) (hw : w ∈ Ici (4.5 : ℝ)) := (critical_power_pos (hv w hw)).ne'
  obtain ⟨A,ha⟩ := positive_bound (ca.div cp hcp) critical_moment_limit
  obtain ⟨M,hm⟩ := positive_bound (cm.div cp hcp) critical_mass_limit
  have he : Tendsto (fun w => criticalPower w / criticalMass w) atTop (𝓝 criticalNorm⁻¹) := by
    simpa only [inv_div] using critical_mass_limit.inv₀ critical_norm_pos.ne'
  obtain ⟨N,hn⟩ := positive_bound (cp.div cm (fun _ hw => (critical_mass_pos hw).ne')) he
  exact ⟨max 1 (max A (max M N)), le_max_left _ _, fun w hw =>
    ⟨(ha w hw).trans (by simp), (hm w hw).trans (by simp), (hn w hw).trans (by simp)⟩⟩

end Zitter.MassScale
