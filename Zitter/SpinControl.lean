/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinGap

/-!
# A saturation test of the integrated spin estimates

Set A = 1, K = 1, E = 1, H = 0, d = 1 and R = 0.
The unit mode on the unit circle realizes q = 1. The scalar tests
alone then also admit smaller charges. They reject doubling q.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X]

/-- Constant data at unit norms pass the scalar tests exactly
for q² ≤ 1. No spectral realization at arbitrary q is asserted. -/
theorem spin_flat_control (ν : Measure X) [IsProbabilityMeasure ν] (q : ℝ) :
    (∀ t : ℝ, 0 < t → ∃ J U : X → ℝ, Integrable (fun x => 2 * J x - U x) ν ∧
      (∀ x, J x ^ 2 ≤ 1) ∧ (∀ x, U x ^ 2 ≤ 4) ∧
      (∫ x, 2 * J x - U x ∂ν) = 4 * q / √(1 + t ^ 2)) ↔ q ^ 2 ≤ 1 := by
  constructor
  · intro hh
    have h := spin_gap (ν := ν) (K := fun _ => 1) (A := fun _ => 1)
      (E := fun _ => 1) (d := 1) (R := 0) (ℓ := 0) (q := q)
      (integrable_const _) (integrable_const _) (integrable_const _)
      (integrable_const _) (fun _ => zero_le_one) (fun _ => zero_le_one)
      (by simp) (by simp) le_rfl (by
        intro t ht r hr
        obtain ⟨J, U, iu, hj, hu, he⟩ := hh t ht
        have hr' : r = fun _ => √(1 + t ^ 2) := funext (fun x => by simp [hr])
        subst r
        refine ⟨integrable_const _, integrable_const _, fun _ => 0, J, U, integrable_const _,
          iu, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hj, by simpa using hu, ?_, by simp⟩
        rw [he, div_eq_mul_one_div]
        simp)
    simpa using h
  · intro h t ht
    let j := q / √(1 + t ^ 2)
    have hj : j ^ 2 ≤ 1 := by
      unfold j
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
      linarith [sq_nonneg t]
    refine ⟨fun _ => j, fun _ => -2 * j, integrable_const _, fun _ => hj, fun _ => ?_, ?_⟩
    · linarith
    · simp [j]
      ring

end Zitter.MassScale
