/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialMovie

/-!
# Integrated spin and a signed dipole

Only the axial time component returns. Integrability of one
weighted component is enough to take the zero-frequency limit.
The center is arbitrary.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {T E : ℝ}

/-- At any nonnegative duration. The conclusion also holds trivially
at T = 0. Every use for a measurement will require positive duration. -/
theorem movie_axial_dipole (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hT : 0 ≤ T) (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T))
    (ret : ∀ x, axialCurrent (profile ψ (T, x)) 0 = axialCurrent (profile ψ (0, x)) 0)
    (j : Fin 3) (d : ℝ)
    (hz : Integrable (fun z => (z.2 j - d) * pseudoDensity (profile ψ z)) (slab T)) :
    2 * m * (∫ z, (z.2 j - d) * pseudoDensity (profile ψ z) ∂slab T) +
      (∫ z, axialCurrent (profile ψ z) j.succ ∂slab T) = 0 := by
  let F (i : Fin 3) (x : Space) := ∫ t in Ioc 0 T, axialCurrent (profile ψ (t, x)) i.succ
  let P (x : Space) := ∫ t in Ioc 0 T, pseudoDensity (profile ψ (t, x))
  have a (i) : ContDiff ℝ 1 (F i) :=
    time_integrated_smooth ((smooth_axial 1 i.succ).comp (smooth_profile hψ)) T
  have h (i) : Integrable (F i) := (axial_bulk hψ.continuous hi i.succ).integral_prod_right
  have hp : Integrable P := (pseudo_bulk hψ.continuous hi).integral_prod_right
  have hz' : Integrable (fun x => (x j - d) * P x) := by
    have s := hz.integral_prod_right
    simp only [integral_const_mul] at s
    exact s
  have div (x : Space) : ∑ i, pd (F i) i x = 2 * m * P x := by
    simpa only [ret, sub_self, sub_zero] using integrated_axial_divergence eq hψ hT x
  rw [slab_weight_pairing (w := fun x => x j - d) (F := fun z => pseudoDensity (profile ψ z)) hz,
    integral_prod_symm _ (axial_bulk hψ.continuous hi j.succ)]
  exact centered_divergence_moment a h hp div j d hz'

end Zitter.SelfField
