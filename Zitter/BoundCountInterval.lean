/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTestCone

/-!
# An interval from two explicit curves and an error on cumulative counts
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B ε d : ℝ} {X Y : ℝ → ℝ}

/-- Use a trial X for the lower endpoint, a possibly different trial
Y for the upper. The same position sample may be used to tune both.
Here z is any known ceiling on the actual dimensionless coupling. -/
theorem count_interval (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (h : μ.real univ ≤ z) (hu : z < 1)
    (hg : 1 / 2 ≤ root z) (hB : B ≠ 0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p : 0 ≤ ε)
    (v : ∀ r : ℝ, 0 ≤ r → |(positions (orbital μ m)).real (Ioi r) - ν.real (Ioi r)| ≤ ε)
    (a : CountCurve z X) (b : CountCurve z Y) (q : 0 ≤ d)
    (e : ∀ r : ℝ, 0 ≤ r → |outside (testLaw m X) r - ν.real (Ioi r)| ≤ d) :
    let L := coneG (fun r => testCos X r * testLaw m X r)
    let U := ∫ r in Ioi (0 : ℝ), testWeight m Y r ∂ν
    let K := 4 / root z - 2
    L - K * (d + ε) ≤ magneticG μ B m ∧ magneticG μ B m ≤ U + K * ε := by
  have i := hz.trans_le h
  have k := count_bracket μ hm hz h hu hB ν p v
    (g := coneG (fun r => testCos X r * testLaw m X r) - (4 / root z - 2) * d)
    ⟨_, _, _, _, a.test_cone hm i hu, q, e, rfl⟩ (b.cumulative hm i hu hg)
  exact ⟨by linarith only [k.1], k.2⟩

/-- Coupling ceiling used in all five synthetic inversions. -/
theorem count_test_cap :
    1 / 2 ≤ root 0.84 ∧ 5.372 ≤ 4 / root 0.84 - 2 ∧ 4 / root 0.84 - 2 ≤ 5.373 := by
  have h := root_pos (by norm_num : (0 : ℝ) < 0.84) (by norm_num)
  have i := root_sq (by norm_num : (0 : ℝ) < 0.84) (by norm_num)
  constructor
  · nlinarith
  rw [le_sub_iff_add_le, le_div_iff₀ h, sub_le_iff_le_add, div_le_iff₀ h]
  constructor <;> nlinarith

end Zitter.BoundElectron
