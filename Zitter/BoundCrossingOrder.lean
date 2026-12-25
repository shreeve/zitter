/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCrosses

/-!
# Sharp order for both readings under a single charge crossing
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {m B r : ℝ}

theorem Crosses.volume_order (o : Crosses μ ν) (v : ν.real univ = μ.real univ)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (j : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) ν)
    (w : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ ∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂ν) (hr : 0 < r) :
    volumeExcess μ r ≤ volumeExcess ν r := by
  let H := fun t => volumeExcess ν t - volumeExcess μ t
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt H (s ^ 2 * (shells ν s - shells μ s)) s := by
    refine ((volume_derivative ν hs).fun_sub (volume_derivative μ hs)).congr_deriv ?_
    rw [v]
    ring
  by_cases p : ∀ s, 0 < s → s ≤ r → shells μ s ≤ shells ν s
  · exact sub_nonneg.mp (from_left (H := H) hr
      (by simpa only [sub_zero] using! (volume_excess_zero ν).sub (volume_excess_zero μ))
      d (fun s hs l => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (p s hs l))))
  push Not at p
  obtain ⟨t, ht, tr, b⟩ := p
  have h := downstream hr d (fun s hs =>
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by
      simpa only [zero_add] using o.potential ht (tr.trans hs) (le_refl (0 : ℝ))
        (by linarith only [b])))
  apply sub_nonneg.mp
  apply le_trans (sub_nonneg.mpr (div_le_div_of_nonneg_right w (by norm_num : (0 : ℝ) ≤ 6)))
  apply le_of_tendsto_of_tendsto ((volume_excess_limit ν j).sub (volume_excess_limit μ i))
    tendsto_const_nhds
  filter_upwards [eventually_ge_atTop r] with s hs using h (mem_Ici.mpr le_rfl) hs hs

/-- If the enclosed charges change order once, the rms comparison
orders both static Dirac readings. Each equality identifies the source. -/
theorem Crosses.readings (o : Crosses μ ν) (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (v : ν.real univ = μ.real univ)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (j : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) ν)
    (w : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ ∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂ν) :
    (orbital μ m).E ≤ (orbital ν m).E ∧ ((orbital μ m).E = (orbital ν m).E ↔ μ = ν) ∧
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) := by
  have e := BoundElectron.volume_order μ ν hm hz hu v (fun _ => o.volume_order v i j w)
  refine ⟨e.1, ⟨?_, fun h => by rw [h]⟩, o.magnetic hm hB hz hu (by rwa [v]) (by rwa [v]) e.1⟩
  intro h
  apply shells_injective
  intro r hr
  have a : 0 < r := hr
  have t := (volume_derivative μ a).unique
    ((volume_derivative ν a).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds a] with s hs using e.2 h s hs))
  rw [v] at t
  linarith only [mul_left_cancel₀ (pow_ne_zero 2 a.ne') t]

end Zitter.BoundElectron
