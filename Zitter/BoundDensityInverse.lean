/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticConcavity

/-!
# Recovery and uniqueness from one minimizing probability curve
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B : ℝ} {n : ℝ → ℝ}

/-- Every minimizer, at any normalization, yields the same observables.
The forward reconstruction functions use only m and the radial density.
In particular the inversion does not take a magnetic reading or a level
as an input. -/
theorem one_density (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (u : TrialDensity n)
    (e : densityEnergy m (shells μ) n = sInf (finiteLevels m (shells μ))) :
    levelFromDensity m n = sInf (finiteLevels m (shells μ)) ∧
    gFromDensity m n = magneticG μ B m ∧
    (∀ r, 0 < r → speedFromDensity m n r =
      speed (orbital μ m).P (orbital μ m).Q r) ∧
    (∀ A : ℝ≥0, sourceFromDensity m n A = μ.real (Iic A)) := by
  have f := orbital_spec μ hm hz hu
  rw [f.finite_least.csInf_eq] at e ⊢
  obtain ⟨c, p, v⟩ := f.density_unique u e
  exact ⟨f.reconstruct_level p v, f.reconstruct_g p v hB,
    fun _ hr => (f.reconstruct_current p v hr).1, reconstruct_source μ hm hz hu p v⟩

theorem no_common_minimizer (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1) (h : μ ≠ ν) (u : TrialDensity n)
    (e : densityEnergy m (shells μ) n = (orbital μ m).E) :
    (orbital ν m).E < densityEnergy m (shells ν) n := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm hz' hu'
  apply (g.density_bound u).1.lt_of_ne
  intro v
  obtain ⟨c, p, a⟩ := f.density_unique u e
  obtain ⟨d, q, b⟩ := g.density_unique u v.symm
  apply h
  apply Measure.ext_of_Iic
  intro A
  have i := (reconstruct_source μ hm hz hu p a A).symm.trans (reconstruct_source ν hm hz' hu' q b A)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp i

/-- The angular and density tests are simultaneously tight for every source.
Both optimizers exist, including when charge is concentrated at zero. -/
theorem density_attainment (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    ∃ n X : ℝ → ℝ, TrialDensity n ∧ TrialAngle X ∧
      (∀ r, 0 < r → localLevel m (shells μ) X r = densityEnergy m (shells μ) n) ∧
      trialG m (μ.real univ) n = magneticG μ B m ∧
      gFromDensity m n = magneticG μ B m ∧
      (∀ A, sourceFromDensity m n A = μ.real (Iic A)) := by
  have f := orbital_spec μ hm hz hu
  have a := one_density μ hm hz hu hB f.trial (f.density_exact.trans f.finite_least.csInf_eq.symm)
  exact ⟨_, _, f.trial, f.optimal_angle.1,
    fun _ hr => (f.optimal_angle.2 _ hr).trans f.density_exact.symm,
    exact_trial_g μ hm hz hu hB f.trial f.density_exact, a.2.1, a.2.2.2⟩

end Zitter.BoundElectron
