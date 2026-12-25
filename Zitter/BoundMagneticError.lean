/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParabola

/-!
# A guaranteed magnetic error bar from a scalar energy calculation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m M z B t : ℝ} {V n : ℝ → ℝ} {a : Orbital}

theorem mass_support (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hM : 0 < M)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    (orbital μ m).E + (M - m) * inferred (magneticG μ B m) ≤ (orbital μ M).E := by
  have d := mass_derivative μ hm hz hu
  have x := mass_convex μ hz hu
  have f := orbital_spec μ hm hz hu
  rw [magneticG, f.radial.inferred_mean f.regular f.localized hm hB]
  rcases lt_trichotomy m M with j|j|j
  · have i := x.le_slope_of_hasDerivAt hm hM j d
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr j)] at i
    linarith only [i]
  · rw [j, sub_self, zero_mul, add_zero]
  have i := x.slope_le_of_hasDerivAt hM hm j d
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr j)] at i
  linarith only [i]

theorem Fits.mean_floor (f : Fits m z V a) (hB : B ≠ 0) :
    root z ≤ inferred (readout m B V a.P a.Q) := by
  obtain ⟨r, hr, e⟩ := f.radial.mean_shell f.regular f.localized f.pos
  rw [f.radial.inferred_mean f.regular f.localized f.mass hB, ← e, fraction,
    le_div_iff₀ (density_positive (f.pos _ hr) _)]
  exact (component_bounds f.charge f.subcritical (f.pos _ hr) (f.lower _ hr).1
    (f.lower _ hr).2).2.2.1

theorem curvature_shift (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (ht : root z - 1 ≤ t) :
    0 < m + 2 * curvature m z * t := by
  have p := root_pos hz hu
  have j : 0 < z ^ 2 + root z * t := by
    linarith only [root_sq hz hu, root_lt_one hz hu, mul_le_mul_of_nonneg_left ht p.le]
  unfold curvature
  field_simp
  linarith only [mul_pos hm j]

/-- For every trial density in the stated class, the squared error in the
mean scalar fraction is bounded by the energy excess. The shift of mass
used in the proof is internal and there is no small-error restriction. -/
theorem density_magnetic_error (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) (u : TrialDensity n) :
    curvature m (μ.real univ) *
      ((3 / 4 : ℝ) * (magneticG μ B m - trialG m (μ.real univ) n)) ^ 2 ≤
      densityEnergy m (shells μ) n - (orbital μ m).E := by
  let x := inferred (magneticG μ B m)
  let y := trialMean m (μ.real univ) n
  let C := curvature m (μ.real univ)
  let M := m + 2 * C * (x - y)
  have a : root (μ.real univ) ≤ x := (orbital_spec μ hm hz hu).mean_floor hB
  have b : y ≤ 1 := (u.mean_range hm hz hu).2
  have p : 0 < M := curvature_shift hm hz hu (sub_le_sub a b)
  have i := mass_support μ hm p hz hu hB
  have j := (orbital_spec μ p hz hu).energy_parabola u hm
    (show M = m + 2 * C * (x - y) from rfl)
  have v : (3 / 4 : ℝ) * (magneticG μ B m - trialG m (μ.real univ) n) = x - y := by
    unfold x y inferred trialG
    ring
  rw [v]
  unfold M C x y at *
  linarith only [i, j]

theorem exact_trial_g (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (u : TrialDensity n) (v : densityEnergy m (shells μ) n = (orbital μ m).E) :
    trialG m (μ.real univ) n = magneticG μ B m := by
  have p := density_magnetic_error μ hm hz hu hB u
  rw [v, sub_self] at p
  have y := nonpos_of_mul_nonpos_right p (curvature_pos hm hz hu)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm y (sq_nonneg _)))).resolve_left (by norm_num))).symm

end Zitter.BoundElectron
