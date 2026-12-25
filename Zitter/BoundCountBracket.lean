/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConeRecovery

/-!
# Data-dependent magnetic certificates with only a charge ceiling
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z Z B ε : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem count_caps_mono (hz : 0 < z) (h : z ≤ Z) (hu : Z < 1) :
    weightCap (root z) ≤ weightCap (root Z) ∧ countAllowance z ≤ countAllowance Z := by
  have v : root Z ≤ root z := Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hz.le h 2) _)
  have i := one_div_le_one_div_of_le (root_pos (hz.trans_le h) hu) v
  unfold weightCap countAllowance
  constructor <;> linarith only [i]

theorem Fits.capped (f : Fits m z V a) (h : z ≤ Z) (hu : Z < 1) :
    CumulativeWeight m Z (countWeight m V a) := by
  obtain ⟨w, u, c, v, i, j⟩ := f.cumulative
  have k := count_caps_mono f.charge h hu
  exact ⟨⟨w.1, fun r hr => Icc_subset_Icc_right k.1 (w.2.1 r hr), w.2.2⟩, u, c,
    fun r hr => Icc_subset_Icc_right k.2 (v r hr), i, j⟩

/-- A single feasible lower candidate and any admissible upper weight
give an interval. Neither has to optimize anything. The measured distribution
may be discrete. Z is the coupling ceiling, in units that include alpha. -/
theorem count_bracket (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (h : μ.real univ ≤ Z) (hu : Z < 1) (hB : B ≠ 0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p : 0 ≤ ε)
    (v : ∀ r : ℝ, 0 ≤ r → |(positions (orbital μ m)).real (Ioi r) - ν.real (Ioi r)| ≤ ε)
    {g : ℝ} {W : ℝ → ℝ} (l : g ∈ countScores m Z ν) (w : CumulativeWeight m Z W) :
    magneticG μ B m ∈ Icc (g - (4 / root Z - 2) * ε)
      ((∫ r in Ioi (0 : ℝ), W r ∂ν) + (4 / root Z - 2) * ε) := by
  have f := orbital_spec μ hm hz (h.trans_lt hu)
  have := f.positions_probability
  have k := f.capped h hu
  have r := (abs_le.mp (k.error p v)).1
  have t := (abs_le.mp (w.error p v)).2
  rw [f.positions_average, f.count_attained (root_pos hz (h.trans_lt hu)) f.floor hB] at r
  rw [f.positions_average] at t
  unfold magneticG
  exact ⟨by linarith only [r, count_weak_duality l k],
    by linarith only [t, f.count_upper hB w.1]⟩

end Zitter.BoundElectron
