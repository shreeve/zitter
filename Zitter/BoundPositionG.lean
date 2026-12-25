/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountCap

/-!
# Exact magnetic response as a minimum of bounded position averages
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z γ B : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.count_attained (f : Fits m z V a) (p : 0 < γ) (b : m * γ ≤ a.E)
    (hB : B ≠ 0) :
    weightedCount (countWeight m V a) (radialLaw a.P a.Q) = readout m B V a.P a.Q := by
  have c := f.exact_weight p b
  refine le_antisymm ?_ (f.count_upper hB c)
  have l := f.count_limit (A := countAux m a) (fun _ hr => (f.count_exact hr).1)
  have t := f.count_integral hB c
  have i := ray_below (F := fun r => -countFlux a (countAux m a) r)
    (by simpa only [neg_zero] using l.1.neg) (by simpa only [neg_zero] using l.2.neg)
    (B := fun r => -countResidual a (countWeight m V a) r) t.1.integrable.neg (by
      intro r hr
      refine ⟨_, (((f.count_deriv hr).mul (f.radial.density_deriv hr)).const_mul _).neg, ?_⟩
      have g := (f.count_exact hr).2.2.2
      simp only [countResidual, countWeight, div_eq_mul_inv] at g ⊢
      linarith only [g])
  rw [integral_neg, t.2, neg_nonpos] at i
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left i (f.radial.weight_pos f.regular f.localized))

/-- A position-only formula, evaluated without differentiating the input.
The scale γ just restricts the set of weights. Any certified lower bound
0 < γ ≤ E/m works. -/
def positionG (m γ : ℝ) (n : ℝ → ℝ) :=
  sInf {g : ℝ | ∃ W, MagneticWeight m (weightCap γ) W ∧ weightedCount W n = g}

theorem Fits.count_minimum (f : Fits m z V a) (p : 0 < γ) (b : m * γ ≤ a.E) (hB : B ≠ 0) :
    IsLeast {g : ℝ | ∃ W, MagneticWeight m (weightCap γ) W ∧
      weightedCount W (radialLaw a.P a.Q) = g} (readout m B V a.P a.Q) := by
  refine ⟨⟨_, f.exact_weight p b, f.count_attained p b hB⟩, ?_⟩
  rintro _ ⟨W, h, rfl⟩
  exact f.count_upper hB h

/-- The static magnetic response of an electron can be read from its
normalized position law. No energy, nuclear shape or magnetic reading
is supplied to the optimization. -/
theorem position_magnetism (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    let a := orbital μ m
    positionG m (root (μ.real univ)) (radialLaw a.P a.Q) = magneticG μ B m := by
  have f := orbital_spec μ hm hz hu
  exact (f.count_minimum (root_pos hz hu) f.floor hB).csInf_eq

end Zitter.BoundElectron
