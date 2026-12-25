/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCumulativeError

/-!
# The probability law for repeated position measurements
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m B : ℝ} {V : ℝ → ℝ} {a : Orbital}

def positions (a : Orbital) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (radialLaw a.P a.Q r))

theorem Fits.positions_probability (f : Fits m z V a) : IsProbabilityMeasure (positions a) := by
  constructor
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] radialLaw a.P a.Q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (f.law.2.2 r hr).le
  rw [positions, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal f.law.1 h, f.law.2.1, ENNReal.ofReal_one]

theorem Fits.positions_average (f : Fits m z V a) (W : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), W r ∂positions a) = weightedCount W (radialLaw a.P a.Q) := by
  rw [positions, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict
    measurableSet_Ioi, inter_self, integral_withDensity_eq_integral_toReal_smul₀
    f.law.1.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [smul_eq_mul, ENNReal.toReal_ofReal (f.law.2.2 r hr).le, mul_comm]

theorem Fits.positions_tail (f : Fits m z V a) {t : ℝ} (p : 0 ≤ t) :
    (positions a).real (Ioi t) = ∫ r in Ioi t, radialLaw a.P a.Q r := by
  have h := f.positions_average ((Ioi t).indicator (fun _ => (1 : ℝ)))
  have q : Ioi (0 : ℝ) ∩ Ioi t = Ioi t := inter_eq_self_of_subset_right (Ioi_subset_Ioi p)
  rw [setIntegral_indicator measurableSet_Ioi, q, setIntegral_const, smul_eq_mul, mul_one,
    weightedCount] at h
  have e : (fun r => (Ioi t).indicator (fun _ => (1 : ℝ)) r * radialLaw a.P a.Q r) =
      (Ioi t).indicator (radialLaw a.P a.Q) := by
    ext r
    by_cases i : r ∈ Ioi t <;> simp [i]
  rwa [e, setIntegral_indicator measurableSet_Ioi, q] at h

/-- The same optimization accepts a finite histogram, an empirical point
measure or the exact radial law. Only the known mass and coupling set the
admissibility tests on the weights. -/
def cumulativeG (m z : ℝ) (ν : Measure ℝ) :=
  sInf {g : ℝ | ∃ W, CumulativeWeight m z W ∧ (∫ r in Ioi (0 : ℝ), W r ∂ν) = g}

theorem Fits.position_minimum (f : Fits m z V a) (hB : B ≠ 0) :
    IsLeast {g : ℝ | ∃ W, CumulativeWeight m z W ∧
      (∫ r in Ioi (0 : ℝ), W r ∂positions a) = g} (readout m B V a.P a.Q) := by
  refine ⟨⟨_, f.cumulative, (f.positions_average _).trans
    (f.count_attained (root_pos f.charge f.subcritical) f.floor hB)⟩, ?_⟩
  rintro _ ⟨W, h, rfl⟩
  rw [f.positions_average]
  exact f.count_upper hB h.1

end Zitter.BoundElectron
