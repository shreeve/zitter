/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBestRatio

/-!
# Integrability and range of the trial magnetic estimate
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {n : ℝ → ℝ}

theorem bestRatio_measurable (z : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => bestRatio z p.1 p.2.1 p.2.2) := by
  unfold bestRatio angleResidual
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const (by fun_prop))

theorem TrialDensity.scalar_range (u : TrialDensity n) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hr : 0 < r) :
    root z * n r ≤ trialScalar m z n r ∧ trialScalar m z n r ≤ n r := by
  have p := scalarPart_bounds hz hu (u.choice hm hz hu hr).1
  exact ⟨mul_le_mul_of_nonneg_right p.1 (u.nonneg _ hr),
    mul_le_of_le_one_left (u.nonneg _ hr) p.2.1⟩

theorem TrialDensity.scalar_int (u : TrialDensity n) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) : IntegrableOn (trialScalar m z n) (Ioi 0) := by
  have i := u.norm.integrable.aemeasurable
  have j := u.coulomb.integrable.aemeasurable
  have k := u.slope.integrable.aemeasurable
  have w := (bestRatio_measurable z).comp_aemeasurable ((i.const_mul m).prodMk (j.prodMk k))
  have a : AEMeasurable (trialRatio m z n) (volume.restrict (Ioi 0)) := w
  have p : Continuous scalarPart :=
    continuous_iff_continuousAt.mpr fun x => (scalarPart_deriv x).continuousAt
  have t := ((p.measurable.comp_aemeasurable a).mul i).aestronglyMeasurable
  have q : AEStronglyMeasurable (trialScalar m z n) (volume.restrict (Ioi 0)) := t
  apply u.norm.integrable.mono' q
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have t := u.scalar_range hm hz hu hr
  have l := mul_nonneg (root_pos hz hu).le (u.nonneg _ hr)
  rw [Real.norm_of_nonneg (l.trans t.1)]
  exact t.2

theorem TrialDensity.mean_range (u : TrialDensity n) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) : trialMean m z n ∈ Icc (root z) 1 := by
  have s := u.scalar_int hm hz hu
  rw [trialMean, mem_Icc, le_div_iff₀ u.live, div_le_one u.live, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (u.norm.integrable.const_mul _) s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
      (u.scalar_range hm hz hu hr).1
  apply integral_mono_ae s u.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
    (u.scalar_range hm hz hu hr).2

end Zitter.BoundElectron
