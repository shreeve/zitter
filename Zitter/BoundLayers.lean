/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCumulative

/-!
# From discrepancies in ball counts to errors in bounded averages
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {M ε : ℝ} {W : ℝ → ℝ}

theorem upper_section (c : ContinuousOn W (Ioi 0)) (h : MonotoneOn W (Ioi 0)) (y : ℝ) :
    let S := {r | y < W r} ∩ Ioi (0 : ℝ)
    S = ∅ ∨ ∃ t, 0 ≤ t ∧ S = Ioi t := by
  intro S
  rcases S.eq_empty_or_nonempty with e|e
  · exact Or.inl e
  have g : (0 : ℝ) ∈ lowerBounds S := fun _ h => (mem_Ioi.mp h.2).le
  have b : BddBelow S := ⟨_, g⟩
  have p := le_csInf e g
  refine Or.inr ⟨sInf S, p, Subset.antisymm ?_ ?_⟩
  · intro r hr
    have a := mem_Ioi.mp hr.2
    have d := c.continuousAt (lt_mem_nhds a)
    have i : ∀ᶠ t in 𝓝[<] r, t ∈ S :=
      mem_nhdsWithin_of_mem_nhds (inter_mem (d.preimage_mem_nhds
        (lt_mem_nhds (show y < W r from hr.1))) (lt_mem_nhds a))
    obtain ⟨t, ht, tr⟩ := (i.and self_mem_nhdsWithin).exists
    exact (csInf_le b ht).trans_lt tr
  intro r hr
  obtain ⟨t, ht, i⟩ := exists_lt_of_csInf_lt e hr
  have q := p.trans_lt (mem_Ioi.mp hr)
  exact ⟨lt_of_lt_of_le (show y < W t from ht.1) (h ht.2 q i.le), q⟩

theorem count_layers (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : ContinuousOn W (Ioi 0)) (d : ∀ r, 0 < r → W r ∈ Icc 0 M) :
    IntegrableOn W (Ioi 0) μ ∧
      (∫ r in Ioi (0 : ℝ), W r ∂μ) =
        ∫ y in Ioc (0 : ℝ) M, μ.real ({r | y < W r} ∩ Ioi 0) := by
  have a : 0 ≤ᵐ[μ.restrict (Ioi (0 : ℝ))] W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (d r hr).1
  have b : W ≤ᵐ[μ.restrict (Ioi (0 : ℝ))] (fun _ => M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (d r hr).2
  have i : IntegrableOn W (Ioi 0) μ := by
    apply (integrable_const M).mono' (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [a, b] with r u v
    rw [Real.norm_of_nonneg u]
    exact v
  refine ⟨i, ?_⟩
  rw [i.integrable.integral_eq_integral_Ioc_meas_le a b]
  apply integral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt (μ.restrict (Ioi 0))
    (volume.restrict (Ioc 0 M)) W] with t ht
  change (μ.restrict _ {r | t ≤ W r}).toReal = _
  change μ.restrict _ {r | t ≤ W r} = μ.restrict _ {r | t < W r} at ht
  rw [ht, Measure.restrict_apply' measurableSet_Ioi]
  rfl

theorem layer_int (μ : Measure ℝ) [IsFiniteMeasure μ] (M : ℝ) (W : ℝ → ℝ) :
    IntegrableOn (fun y => μ.real ({r | y < W r} ∩ Ioi 0)) (Ioc (0 : ℝ) M) := by
  have a : Antitone (fun y => μ.real ({r | y < W r} ∩ Ioi 0)) :=
    fun _ _ h => measureReal_mono (fun _ k => ⟨lt_of_le_of_lt h k.1, k.2⟩)
  apply (integrable_const (μ.real univ)).mono' a.measurable.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

end Zitter.BoundElectron
