/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSecondFlux

/-!
# The sharp lower energy at given second and bounded fourth charge moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m w : ℝ} {H : ℝ≥0}

/-- An order weaker than comparison by volume integrals. The first
integrals of the potentials need not themselves be ordered. -/
theorem second_area_order (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : ν.real univ = μ.real univ) (b : ∀ r, 0 < r → secondArea ν r ≤ secondArea μ r) :
    (orbital ν m).E ≤ (orbital μ m).E ∧ ((orbital ν m).E = (orbital μ m).E ↔ μ = ν) := by
  by_cases h : μ = ν
  · simp [h]
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm (by rwa [e]) (by rwa [e])
  have x := f.secondFlux_limits ν
  have y := f.secondFlux_limits μ
  have i := (f.trial.field f g).1
  have j := ray_below
    (F := fun r => secondFlux ν m (orbital μ m) r - secondFlux μ m (orbital μ m) r)
    (by simpa only [sub_zero] using x.1.sub y.1) (by simpa only [sub_zero] using x.2.sub y.2)
    i (by
      intro r hr
      refine ⟨_, (f.secondFlux_step ν hr).fun_sub (f.secondFlux_step μ hr), ?_⟩
      rw [e]
      linarith only [mul_le_mul_of_nonpos_right (b r hr) (f.steepness_step hr).2.2.le])
  have a := strict_field_shift μ ν hm hz hu g.charge g.subcritical h
  have v := sub_neg.mp (a.trans_le
    (div_nonpos_of_nonpos_of_nonneg j (f.radial.weight_pos f.regular f.localized).le))
  exact ⟨v.le, fun k => (v.ne k).elim, fun k => (h k).elim⟩

theorem endpoints_fourth (p : 0 ≤ w) {z : ℝ} (q : w ≤ z) (H : ℝ≥0) :
    (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂endpoints z w H) = w * (H : ℝ) ^ 4 := by
  rw [endpoints_eval p q]
  simp

/-- If the second moment is at least wH^2 and the fourth moment at
most wH^4, placing charge w at H and the rest at zero attains the
unique minimum. No support restriction is imposed on the competitor. -/
theorem sharp_fourth_floor (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 4) μ)
    (a : w * (H : ℝ) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (b : (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂μ) ≤ w * (H : ℝ) ^ 4) :
    let ν := endpoints (μ.real univ) w H
    (orbital ν m).E ≤ (orbital μ m).E ∧ ((orbital ν m).E = (orbital μ m).E ↔ μ = ν) :=
  second_area_order μ _ hm hz hu (endpoints_total p q H)
    (fun _ hr => fourth_area μ p q i j a b hr)

/-- Equality of both moment constraints at the minimizing competitor. -/
theorem fourth_attainment {z : ℝ} (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) :
    let ν := endpoints z w H
    ν.real univ = z ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂ν) = w * (H : ℝ) ^ 2 ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂ν) = w * (H : ℝ) ^ 4 :=
  ⟨endpoints_total p q H, endpoints_square p q H, endpoints_fourth p q H⟩

end Zitter.BoundElectron
