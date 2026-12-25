/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiTail

/-!
# Compressing and expanding a fixed nuclear profile
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {r s : ℝ}

theorem dilate_kernel (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s : ℝ) (hr : 0 < r) :
    shells (dilate μ s) r =
      -(∫ t : ℝ≥0, (max r ((s.toNNReal : ℝ) * (t : ℝ)))⁻¹ ∂μ) := by
  have i := shell_int (dilate μ s) hr
  rw [shells, dilate, integral_map (by fun_prop) i.aestronglyMeasurable]
  simp only [NNReal.coe_mul]

theorem dilation_continuous (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    Continuous (fun s => shells (dilate μ s) r) := by
  simp_rw [dilate_kernel μ _ hr]
  apply Continuous.neg
  rw [continuous_iff_continuousAt]
  intro s
  let F := fun s : ℝ => fun t : ℝ≥0 => (max r ((s.toNNReal : ℝ) * (t : ℝ)))⁻¹
  refine tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := F s) (l := 𝓝 s) (fun _ => r⁻¹) ?_ ?_ (integrable_const _) ?_
  · apply Eventually.of_forall
    intro x
    unfold F
    fun_prop
  · filter_upwards with x
    filter_upwards with t
    unfold F
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hr.le.trans (le_max_left _ _)))]
    exact inv_anti₀ hr (le_max_left _ _)
  filter_upwards with t
  have c : Continuous (fun x : ℝ => F x t) := by
    unfold F
    fun_prop (disch := intro x; exact (hr.trans_le (le_max_left _ _)).ne')
  exact c.tendsto s

theorem dilution_vanishes (h : μ {0} = 0) (hr : 0 < r) :
    Tendsto (fun s => shells (dilate μ s) r) atTop (𝓝 0) := by
  let F := fun s : ℝ => fun t : ℝ≥0 => (max r ((s.toNNReal : ℝ) * (t : ℝ)))⁻¹
  have z : Tendsto (fun s => ∫ t, F s t ∂μ) atTop (𝓝 (∫ _ : ℝ≥0, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ => 0) (fun _ => r⁻¹) ?_ ?_ (integrable_const _) ?_
    · filter_upwards with x
      unfold F
      fun_prop
    · filter_upwards with x
      filter_upwards with t
      unfold F
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hr.le.trans (le_max_left _ _)))]
      exact inv_anti₀ hr (le_max_left _ _)
    have a : ∀ᵐ t ∂μ, t ≠ 0 := by simpa [ae_iff] using h
    filter_upwards [a] with t ht
    have p := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have v : Tendsto (fun s : ℝ => s * (t : ℝ)) atTop atTop :=
      tendsto_id.atTop_mul_const p
    refine (tendsto_inv_atTop_zero.comp v).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), v.eventually (eventually_ge_atTop r)] with s hs j
    dsimp only [F, Function.comp_apply]
    rw [Real.coe_toNNReal _ hs, max_eq_right j]
  simp_rw [dilate_kernel μ _ hr]
  simpa only [integral_zero, neg_zero] using z.neg

theorem dilate_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    dilate μ 0 = singleShell (μ.real univ) 0 := by
  rw [dilate, singleShell, ofReal_measureReal, ← Measure.map_const]
  simp

end Zitter.BoundElectron
