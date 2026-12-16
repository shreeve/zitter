/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialFourier

/-!
# A spin sum rule on one slice

Twice the mass times a dipole of the pseudoscalar equals
minus the integrated axial spin component. Only that signed
density needs a first moment, not the number density.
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

/-- For a divergence proportional to a signed source, only a moment
of the source is needed. Translating the center leaves the identity
unchanged even when the coefficient vanishes. -/
theorem centered_divergence_moment {F : Fin 3 → Space → ℝ} {P : Space → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hi : ∀ i, Integrable (F i))
    (hp : Integrable P) (div : ∀ x, ∑ i, pd (F i) i x = c * P x)
    (j : Fin 3) (d : ℝ) (hz : Integrable (fun x => (x j - d) * P x)) :
    c * (∫ x, (x j - d) * P x) + (∫ x, F j x) = 0 := by
  have hu : Integrable (fun y => y j * P y) := by
    have e (y : Space) : y j * P y = (y j - d) * P y + d * P y := by ring
    simp_rw [e]
    exact hz.add (hp.const_mul d)
  have h := divergence_moment hf hi (hp.const_mul c) div j
    (by simpa only [mul_left_comm c] using hu.const_mul c)
  simp only [mul_left_comm _ c, integral_const_mul] at h
  have zero := spatial_divergence_zero hf hi (hp.const_mul c) div
  rw [integral_const_mul] at zero
  simp_rw [sub_mul]
  rw [integral_sub hu (hp.const_mul d), integral_const_mul]
  linear_combination h - d * zero

/-- The choice of origin d is immaterial. The moment hypothesis is only on P. -/
theorem axial_dipole (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3) (d : ℝ)
    (hz : Integrable (fun y => (y j - d) * pseudoDensity (ψ (slice t y)))) :
    2 * m * (∫ y, (y j - d) * pseudoDensity (ψ (slice t y))) +
      (∫ y, axialCurrent (ψ (slice t y)) j.succ) = 0 :=
  centered_divergence_moment (F := fun i y => axialCurrent (ψ (slice t y)) i.succ)
    (fun i => (smooth_axial 1 i.succ).comp (hψ.comp (smooth_slice t)))
    (fun i => axial_integrable hψ.continuous hi i.succ) (pseudo_integrable hψ.continuous hi)
    (axial_slice eq hψ ht) j d hz

/-- In spin units the factor of two cancels. -/
theorem spin_dipole_rule (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (d : ℝ)
    (hz : Integrable (fun y => (y 2 - d) * pseudoDensity (ψ (slice t y)))) :
    (∫ y, spinProjection (ψ (slice t y))) =
      -m * (∫ y, (y 2 - d) * pseudoDensity (ψ (slice t y))) := by
  have h := axial_dipole eq hψ ht hi 2 d hz
  simp only [show (2:Fin 3).succ = 3 by rfl, axial_z, integral_const_mul] at h
  linarith

end Zitter.SelfField
