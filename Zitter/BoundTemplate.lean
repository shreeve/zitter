/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCounts

/-!
# Finite position data and freely chosen reference ions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z y B ε : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

theorem Fits.count_comparison (f : Fits m z V a) (g : Fits m y W b)
    (hB : B ≠ 0) (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions a).real (Ioi r) - (positions b).real (Ioi r)| ≤ ε) :
    readout m B V a.P a.Q - readout m B W b.P b.Q ≤ (4 / root y - 2) * ε := by
  have := f.positions_probability
  have := g.positions_probability
  have d := (abs_le.mp (g.cumulative.error p h)).2
  rw [f.positions_average, g.positions_average,
    g.count_attained (root_pos g.charge g.subcritical) g.floor hB] at d
  exact (sub_le_sub_right (f.count_upper hB g.cumulative.1) _).trans d

/-- A reference need not have the correct charge or charge profile.
A reference chosen after inspecting the data is permitted. The fit error
is measured by actual disagreement with the same outside-ball counts. -/
theorem magnetic_template (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hy : 0 < ν.real univ) (hv : ν.real univ < 1)
    {data : ℝ → ℝ} {d : ℝ} (p : 0 ≤ ε + d)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions (orbital μ m)).real (Ioi r) - data r| ≤ ε)
    (k : ∀ r : ℝ, 0 ≤ r → |(positions (orbital ν m)).real (Ioi r) - data r| ≤ d) :
    magneticG μ B m ∈ Icc (magneticG ν B m - (4 / root (μ.real univ) - 2) * (ε + d))
      (magneticG ν B m + (4 / root (ν.real univ) - 2) * (ε + d)) := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm hy hv
  have q (r : ℝ) (hr : 0 ≤ r) : |(positions (orbital μ m)).real (Ioi r) -
      (positions (orbital ν m)).real (Ioi r)| ≤ ε + d := by
    refine (abs_sub_le _ (data r) _).trans (add_le_add (h r hr) ?_)
    rw [abs_sub_comm]
    exact k r hr
  have l := g.count_comparison f hB p (fun r hr => by rw [abs_sub_comm]; exact q r hr)
  have u := f.count_comparison g hB p q
  unfold magneticG
  constructor <;> linarith only [l, u]

end Zitter.BoundElectron
