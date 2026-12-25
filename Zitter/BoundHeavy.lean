/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiTest

/-!
# Extremal comparisons shared by all heavier leptons
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n z w B E Y R : ℝ} {H S : ℝ≥0} {μ ν : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem crosses_shell (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (H : ℝ≥0) :
    Crosses μ (singleShell (μ.real univ) H) := by
  intro A C i j
  by_cases a : H ≤ A
  · have b : H ∈ Iic C := a.trans i
    simpa [singleShell, Measure.dirac_apply' _ measurableSet_Iic, b] using
      measure_mono (μ := μ) (subset_univ (Iic C))
  have d : H ∉ Iic A := a
  simp [singleShell, Measure.dirac_apply' _ measurableSet_Iic, d] at j

theorem endpoints_cross (p : 0 ≤ w) (q : w ≤ μ.real univ) (s : ∀ᵐ r ∂μ, r ≤ H) :
    Crosses (endpoints (μ.real univ) w H) μ := by
  intro A C i j
  rcases le_or_gt H C with a|a
  · have b := endpoints_total p q H
    have v : endpoints (μ.real univ) w H univ = μ univ := by
      have t := congrArg ENNReal.ofReal b
      rwa [ofReal_measureReal, ofReal_measureReal] at t
    refine (measure_mono (subset_univ _)).trans (v.trans_le (measure_mono_ae ?_))
    filter_upwards [s] with r hr using fun _ => hr.trans a
  have d : H ∉ Iic C := a.not_ge
  have e : H ∉ Iic A := (i.trans_lt a).not_ge
  have v : endpoints (μ.real univ) w H (Iic C) = endpoints (μ.real univ) w H (Iic A) := by
    simp [endpoints, singleShell, Measure.dirac_apply' _ measurableSet_Iic, d, e]
  exact v.trans_le (j.le.trans (measure_mono (Iic_subset_Iic.mpr i)))

/-- An upper limit at the light mass implies an upper limit on the
extra energy between masses. Equality requires the two sources to agree. -/
theorem Crosses.increment (o : Crosses μ ν) (hm : 0 < m) (i : m < n)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (a : ν.real univ = μ.real univ) (j : (orbital μ m).E ≤ (orbital ν m).E) :
    (orbital μ n).E - (orbital μ m).E ≤ (orbital ν n).E - (orbital ν m).E ∧
      ((orbital μ n).E - (orbital μ m).E = (orbital ν n).E - (orbital ν m).E ↔ μ = ν) := by
  by_cases h : μ = ν
  · simp [h]
  have d := o.heavier hm i hz hu (by rwa [a]) (by rwa [a]) h j
  have b : (orbital μ n).E - (orbital μ m).E < (orbital ν n).E - (orbital ν m).E := by
    linarith only [d]
  exact ⟨b.le, iff_of_false b.ne h⟩

theorem shell_heavy (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (i : m < n) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : (orbital μ m).E = (orbital (singleShell (μ.real univ) H) m).E) :
    let ν := singleShell (μ.real univ) H
    (orbital μ n).E ≤ (orbital ν n).E ∧ ((orbital μ n).E = (orbital ν n).E ↔ μ = ν) := by
  have v := (crosses_shell μ H).increment hm i hz hu (single_total hz.le H) e.le
  rwa [e, sub_le_sub_iff_right, sub_left_inj] at v

end Zitter.BoundElectron
