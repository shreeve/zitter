/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityInverse

/-!
# Uniform control of the mass dependence of the magnetic ratio
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m M B : ℝ}

/-- The departure from the tangent in the mass direction is controlled
by the point-Coulomb charge alone. -/
theorem mass_quadratic (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hM : 0 < M)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    (orbital μ M).E - (orbital μ m).E - (M - m) * inferred (magneticG μ B m) ∈
      Icc 0 ((μ.real univ) ^ 2 / (2 * m * root (μ.real univ)) * (M - m) ^ 2) := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec μ hM hz hu
  have i := exact_trial_g μ hm hz hu hB f.trial f.density_exact
  have v : trialMean m (μ.real univ) (density (orbital μ m).P (orbital μ m).Q) =
      inferred (magneticG μ B m) := by
    rw [← i, trialG, inferred]
    ring
  let C := curvature m (μ.real univ)
  let t := (M - m) / (2 * C)
  have p : 0 < C := curvature_pos hm hz hu
  have y : 2 * C * t = M - m := mul_div_cancel₀ _ (by positivity)
  have j : M = m + 2 * C * t := by linarith only [y]
  have z : C * t ^ 2 = (μ.real univ) ^ 2 / (2 * m * root (μ.real univ)) * (M - m) ^ 2 := by
    have := root_pos hz hu
    unfold t C curvature
    field_simp
  have b := g.energy_parabola f.trial hm j
  change _ ≤ _ + 2 * C * t * _ + C * t ^ 2 at b
  rw [f.density_exact, y, v, z] at b
  exact ⟨by linarith only [mass_support μ hm hM hz hu hB], by linarith only [b]⟩

/-- A shape-independent bound for the change between two positive masses.
No bound on the nuclear size or its moments enters. -/
theorem magnetic_modulus (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hi : m < M)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    magneticG μ B M - magneticG μ B m ∈
      Icc 0 (2 * (μ.real univ) ^ 2 / (3 * root (μ.real univ)) * (M / m - m / M)) := by
  have hM := hm.trans hi
  have i := (mass_quadratic μ hm hM hz hu hB).2
  have j := (mass_quadratic μ hM hm hz hu hB).2
  refine ⟨sub_nonneg.mpr (magnetic_mass μ hm hi hz hu hB).1, ?_⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hi)
  have e : (M - m) * (2 * μ.real univ ^ 2 / (3 * root (μ.real univ)) * (M / m - m / M)) =
      4 / 3 * (μ.real univ ^ 2 / (2 * m * root (μ.real univ)) * (M - m) ^ 2 +
        μ.real univ ^ 2 / (2 * M * root (μ.real univ)) * (m - M) ^ 2) := by
    have := root_pos hz hu
    field_simp
    ring
  rw [e]
  unfold inferred at i j
  linarith only [i, j]

end Zitter.BoundElectron
