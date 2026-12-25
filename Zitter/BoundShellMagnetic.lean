/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEnclosed

/-!
# A thin shell gives the sharp upper magnetic response at a given energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B z E : ℝ} {A : ℝ≥0}

theorem spherical_magnetic_compare (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1)
    (h : ∀ s t, 0 < s → s ≤ t →
      (orbital μ m).E - (orbital ν m).E + shells ν s - shells μ s < 0 →
      (orbital μ m).E - (orbital ν m).E + shells ν t - shells μ t ≤ 0) :
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm hz' hu'
  obtain ⟨t, e⟩ := f.compare_magnetic g h hB
  exact ⟨t, fun i => shells_injective μ ν (e i).2, congrArg (fun ξ => magneticG ξ B m)⟩

/-- A single thin shell wins against any charge of the same strength whose
level is no higher. There is no moment or support assumption. -/
theorem shell_magnetic_ceiling (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : (orbital μ m).E ≤ (orbital (singleShell (μ.real univ) A) m).E) :
    let ν := singleShell (μ.real univ) A
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) := by
  have t := single_total hz.le A
  refine spherical_magnetic_compare _ _ hm hB hz hu (by rwa [t]) (by rwa [t]) ?_
  intro r s hr i v
  have hs := hr.trans_le i
  rw [show shells (singleShell (μ.real univ) A) s =
    -((μ.real univ) * (max s (A : ℝ))⁻¹) by rw [shells, single_eval hz.le]]
  rcases le_total (A : ℝ) s with k|k
  · rw [max_eq_left k, ← div_eq_mul_inv, ← neg_div, ← point]
    linarith only [e, (shells_above_point μ s hs).1]
  rw [max_eq_right k]
  rw [show shells (singleShell (μ.real univ) A) r =
    -((μ.real univ) * (A : ℝ)⁻¹) by
      rw [shells, single_eval hz.le, max_eq_right (i.trans k)]] at v
  linarith only [v, (spherical_source μ).1.potential hr hs i]

/-- A single shell simultaneously maximizes the energy and the magnetic
factor over the entire positive spherical rms ball. -/
theorem sharp_magnetic_ceiling (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (ha : 0 < (A : ℝ)) (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (h : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (A : ℝ) ^ 2) :
    let ν := singleShell (μ.real univ) A
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) :=
  shell_magnetic_ceiling μ hm hB hz hu (sharp_rms_ceiling μ hm hz hu ha i h).1

/-- Given just the total charge and the energy, one unique shell realizes
the largest possible magnetic reading. No radius is required as input. -/
theorem sharp_energy_magnetic (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (u : E < m) :
    ∃ R : ℝ, 0 < R ∧ shellEnergy m z R = E ∧
    ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → μ.real univ = z → (orbital μ m).E ≤ E →
      let ν := singleShell z R.toNNReal
      magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) := by
  obtain ⟨R, ⟨p, i⟩, _⟩ := shell_calibration hm hz hu l u
  refine ⟨R, p, i, ?_⟩
  intro μ _ v t
  subst z
  exact shell_magnetic_ceiling μ hm hB hz hu (t.trans i.ge)

end Zitter.BoundElectron
