/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPositions

/-!
# Magnetic inference for samples and binned data
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B ε : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- No smoothness assumption on the observed distribution. The only
data quality input is an absolute error bound on the fractions outside
all radii. This applies even when the two measures are mutually singular. -/
theorem Fits.cumulative_error (f : Fits m z V a) (hB : B ≠ 0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions a).real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    |readout m B V a.P a.Q - cumulativeG m z ν| ≤ (4 / root z - 2) * ε := by
  have := f.positions_probability
  let C := (4 / root z - 2) * ε
  let S := {g : ℝ | ∃ W, CumulativeWeight m z W ∧ (∫ r in Ioi (0 : ℝ), W r ∂ν) = g}
  have j := f.position_minimum hB
  have b : readout m B V a.P a.Q - C ∈ lowerBounds S := by
    rintro _ ⟨W, u, rfl⟩
    exact sub_le_comm.mp ((sub_le_sub_right (j.2 ⟨W, u, rfl⟩) _).trans
      (abs_le.mp (u.error p h)).2)
  obtain ⟨W, u, e⟩ := j.1
  have x : (∫ r in Ioi (0 : ℝ), W r ∂ν) ∈ S := ⟨_, u, rfl⟩
  have v := (abs_le.mp (u.error p h)).1
  rw [e] at v
  have w := csInf_le (show BddBelow S from ⟨_, b⟩) x
  have l := le_csInf (show S.Nonempty from ⟨_, x⟩) b
  change |readout m B V a.P a.Q - sInf S| ≤ C
  exact abs_le.mpr ⟨v.trans (sub_le_sub_left w _), sub_le_comm.mp l⟩

theorem cumulative_magnetism (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions (orbital μ m)).real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    |magneticG μ B m - cumulativeG m (μ.real univ) ν| ≤ (4 / root (μ.real univ) - 2) * ε :=
  (orbital_spec μ hm hz hu).cumulative_error hB ν p h

/-- A model discrimination statement independent of the optimization.
Agreement in all ball fractions forces agreement in magnetic response. -/
theorem magnetic_counts (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (e : ν.real univ = μ.real univ) (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions (orbital μ m)).real (Ioi r) -
      (positions (orbital ν m)).real (Ioi r)| ≤ ε) :
    |magneticG μ B m - magneticG ν B m| ≤ (4 / root (μ.real univ) - 2) * ε := by
  have g := orbital_spec ν hm (by rwa [e]) (by rwa [e])
  have := g.positions_probability
  have k := cumulative_magnetism μ hm hz hu hB _ p h
  rw [← e, cumulativeG, (g.position_minimum hB).csInf_eq, e] at k
  exact k

end Zitter.BoundElectron
