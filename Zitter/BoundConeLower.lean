/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConeDual

/-!
# A magnetic lower certificate from one feasible candidate
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z B ε : ℝ} {V W n l j : ℝ → ℝ} {a : Orbital}

/-- Trial outside-ball fractions, also well defined for a continuously
varying threshold when the measured data are a step function. -/
def outside (n : ℝ → ℝ) (t : ℝ) := ∫ r in Ioi t, n r

theorem ConeDensity.realize (q : ConeDensity m n l j) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ t : ℝ, 0 ≤ t → ν.real (Ioi t) = outside n t) ∧
      ∀ W, (∫ r in Ioi (0 : ℝ), W r ∂ν) = weightedCount W n := by
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (n r))
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using q.nonneg _ hr
  have e (W : ℝ → ℝ) : (∫ r in Ioi (0 : ℝ), W r ∂ν) = weightedCount W n := by
    unfold ν
    rw [restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_self,
      integral_withDensity_eq_integral_toReal_smul₀
        q.prob.integrable.aemeasurable.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [h] with r hr
    rw [smul_eq_mul, ENNReal.toReal_ofReal hr, mul_comm]
  refine ⟨ν, ⟨?_⟩, ?_, e⟩
  · unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal q.prob h, q.unit, ENNReal.ofReal_one]
  intro t ht
  have d := e ((Ioi t).indicator (fun _ => (1 : ℝ)))
  have w : Ioi (0 : ℝ) ∩ Ioi t = Ioi t := inter_eq_self_of_subset_right (Ioi_subset_Ioi ht)
  have g : (fun r => (Ioi t).indicator (fun _ => (1 : ℝ)) r * n r) = (Ioi t).indicator n := by
    ext r
    by_cases i : r ∈ Ioi t <;> simp [i]
  rwa [setIntegral_indicator measurableSet_Ioi, w, setIntegral_const, smul_eq_mul, mul_one,
    weightedCount, g, setIntegral_indicator measurableSet_Ioi, w] at d

theorem Fits.cone_lower (f : Fits m z V a) (hB : B ≠ 0) (q : ConeDensity m n l j) (p : 0 ≤ ε)
    (d : ∀ r, 0 ≤ r → |(positions a).real (Ioi r) - outside n r| ≤ ε) :
    coneG l - (4 / root z - 2) * ε ≤ readout m B V a.P a.Q := by
  have := f.positions_probability
  obtain ⟨ν, i, k, e⟩ := q.realize
  have v := f.cumulative.error (μ := positions a) (ν := ν) p (fun r hr => by
    rw [k r hr]
    exact d r hr)
  rw [e, f.positions_average, f.count_attained (root_pos f.charge f.subcritical) f.floor hB] at v
  linarith only [(abs_le.mp v).1, q.weak_dual f.cumulative.1]

end Zitter.BoundElectron
