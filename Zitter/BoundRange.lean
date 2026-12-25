/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBlend

/-!
# All and only the possible 1s energies at one measured charge radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z E : ℝ} {A : ℝ≥0}

theorem second_positive (μ : Measure ℝ≥0)
    (h : 0 < ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) : μ (Ioi 0) ≠ 0 := by
  intro e
  have a : (fun R : ℝ≥0 => (R : ℝ) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with R b
    have q : R = 0 := le_antisymm (le_of_not_gt b) (by positivity)
    simp [q]
  rw [integral_congr_ae a, integral_zero] at h
  exact h.false

/-- An exact characterization, including attainability of every interior energy.
The nuclear input is just a total charge z and a positive rms radius A. The
electronic level is specified by the Cartesian equation and its boundary conditions.
No maximum support radius is assumed. -/
theorem rms_energy_range (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (ha : 0 < (A : ℝ)) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧ IsLeast (levels m (shells μ)) E)
    ↔ E ∈ Ioc (m * root z) (orbital (singleShell z A) m).E := by
  constructor
  · rintro ⟨μ, i, t, j, r, l⟩
    subst z
    have p := second_positive μ (by rw [r]; positivity)
    have f := orbital_spec μ hm hz hu
    have h := orbital_strict μ hm hz hu p
    rw [finiteShift, sub_pos, lt_div_iff₀ hm, mul_comm] at h
    rw [l.unique f.least]
    exact ⟨h, (sharp_rms_ceiling μ hm hz hu ha j r.le).1⟩
  · rintro ⟨l, u⟩
    have p : 0 < E / m - root z := sub_pos.mpr ((lt_div_iff₀ hm).mpr (by rwa [mul_comm]))
    obtain ⟨μ, i, t, j, r, _, w⟩ := rms_alone hm hz hu A ha p
    rw [finiteShift, t, sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hm] at w
    have v := single_total hz.le A
    obtain ⟨s, hs, b⟩ := blend_energy hm hz hu t v w.le u
    have a := blend_total hs t v
    have x := blend_eval hs j (single_int z A _)
    refine ⟨blend μ (singleShell z A) s, inferInstance, a, x.1, ?_, ?_⟩
    · rw [x.2, r, single_eval hz.le]
      ring
    · rw [← b]
      exact (orbital_spec _ hm (by rwa [a]) (by rwa [a])).least

end Zitter.BoundElectron
