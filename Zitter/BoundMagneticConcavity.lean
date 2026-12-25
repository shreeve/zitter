/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityCertificate

/-!
# A quantitative link between concavity and magnetic contrast
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z t B : ℝ} {n : ℝ → ℝ} {μ ν : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TrialDensity.affine (u : TrialDensity n) (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    densityEnergy m (shells (blend μ ν t)) n =
      (1 - t) * densityEnergy m (shells μ) n + t * densityEnergy m (shells ν) n := by
  let A := fun ξ : Measure ℝ≥0 => fun r => densityKinetic m n r + shells ξ r * n r
  have i : IntegrableOn (A μ) (Ioi 0) :=
    (u.kinetic_int hm).integrable.add (u.potential_int (orbital_spec μ hm hz hu))
  have j : IntegrableOn (A ν) (Ioi 0) :=
    (u.kinetic_int hm).integrable.add (u.potential_int (orbital_spec ν hm hz' hu'))
  have p : (∫ r in Ioi (0 : ℝ), A (blend μ ν t) r) =
      (1 - t) * (∫ r in Ioi (0 : ℝ), A μ r) + t * ∫ r in Ioi (0 : ℝ), A ν r := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i.integrable.const_mul _) (j.integrable.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [A, blend_potential μ ν ht (mem_Ioi.mp hr)]
    ring
  unfold A at p
  unfold densityEnergy
  rw [p]
  ring

/-- Compare the level in an actual mixture to the chord between its
endpoint levels. Magnetic mismatch at either endpoint gives a lower
bound on the departure from linearity. -/
theorem magnetic_concavity (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : ν.real univ = μ.real univ) (ht : t ∈ Icc (0 : ℝ) 1) (hB : B ≠ 0) :
    let ξ := blend μ ν t
    let w := 9 * curvature m (μ.real univ) / 16
    let a := magneticG μ B m
    let b := magneticG ν B m
    let g := magneticG ξ B m
    let D := (orbital ξ m).E - ((1 - t) * (orbital μ m).E + t * (orbital ν m).E)
    w * ((1 - t) * (a - g) ^ 2 + t * (b - g) ^ 2) ≤ D ∧
      w * t * (1 - t) * (a - b) ^ 2 ≤ D := by
  let ξ := blend μ ν t
  have v : ξ.real univ = μ.real univ := blend_total ht rfl e
  have z' : 0 < ν.real univ := by rwa [e]
  have u' : ν.real univ < 1 := by rwa [e]
  have f := orbital_spec ξ hm (by rwa [v]) (by rwa [v])
  have g := exact_trial_g ξ hm f.charge f.subcritical hB f.trial f.density_exact
  have i := density_magnetic_error μ hm hz hu hB f.trial
  have j := density_magnetic_error ν hm z' u' hB f.trial
  rw [v] at g
  rw [g] at i
  rw [e, g] at j
  have k := (f.trial.affine hm hz hu z' u' ht).symm.trans f.density_exact
  have p := mul_le_mul_of_nonneg_left i (sub_nonneg.mpr ht.2)
  have q := mul_le_mul_of_nonneg_left j ht.1
  have c := mul_nonneg (curvature_pos hm hz hu).le (sq_nonneg
    ((1 - t) * magneticG μ B m + t * magneticG ν B m - magneticG ξ B m))
  dsimp only
  unfold ξ at *
  constructor <;> linarith only [k, p, q, c]

end Zitter.BoundElectron
