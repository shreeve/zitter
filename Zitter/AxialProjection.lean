/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialTransport

/-!
# The cost of a signed pseudoscalar moment

Project the pseudoscalar part of the Fierz remainder onto a
spatial or spacetime weight. The estimate is homogeneous and
valid even at nodes. A detectable moment spends part of the
difference in the energy and speed estimate.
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

private theorem projected_nonneg (u : Col) (m E w r : ℝ) :
    0 ≤ w^2 * waveCurrent u 0 * (r*r) +
      2*m * (w * pseudoDensity u) * r + scalarRemainder m E u := by
  rcases (density_nonneg u).eq_or_lt with h | h
  · have e := pseudo_le_density u
    rw [← h, abs_nonpos_iff] at e
    simpa only [← h, e, mul_zero, zero_mul, zero_add] using remainder_nonneg m E u
  apply nonneg_of_mul_nonneg_right _ h
  have z : waveCurrent u 0 * scalarRemainder m E u =
      (m * pseudoDensity u)^2 + (m * scalarDensity u - E * waveCurrent u 0)^2 :=
    mul_div_cancel₀ _ h.ne'
  rw [mul_add, z]
  linarith only [sq_nonneg (r*w*waveCurrent u 0 + m*pseudoDensity u),
    sq_nonneg (m * scalarDensity u - E * waveCurrent u 0)]

theorem scalarRemainder_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hT : 0 < T) (m E : ℝ) :
    Integrable (fun z => scalarRemainder m E (profile ψ z)) (slab T) := by
  have e (u : Col) : scalarRemainder m E u =
      (m^2 + E^2) * waveCurrent u 0 - 2*m*E * scalarDensity u - m^2 * speedDensity u := by
    linarith [speed_split m E u]
  simp_rw [e]
  exact (((slab_charge hψ charge hT).1.const_mul _).sub
    ((scalar_integrable hψ charge hT).const_mul _)).sub
    ((speed_integrable hψ charge hT).const_mul _)

theorem pseudo_moment_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hT : 0 < T) {w : ℝ × Space → ℝ} (cw : Continuous w)
    (hw : Integrable (fun z => w z ^ 2 * waveCurrent (profile ψ z) 0) (slab T)) :
    Integrable (fun z => w z * pseudoDensity (profile ψ z)) (slab T) := by
  have c := cw.mul ((smooth_pseudo 1).continuous.comp (profile_continuous hψ))
  apply (hw.add (slab_charge hψ charge hT).1).mono' c.aestronglyMeasurable
  filter_upwards with z
  change ‖w z * pseudoDensity (profile ψ z)‖ ≤
    w z ^ 2 * waveCurrent (profile ψ z) 0 + waveCurrent (profile ψ z) 0
  rw [Real.norm_eq_abs, abs_mul, ← add_one_mul]
  exact mul_le_mul (by nlinarith [sq_nonneg (|w z| - 1), sq_abs (w z)])
    (pseudo_le_density _) (abs_nonneg _) (by positivity)

/-- A single weighted pseudoscalar measurement lower-bounds the
integrated Fierz remainder, with no division by a second moment. -/
theorem axial_projection (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hT : 0 < T) {w : ℝ × Space → ℝ} (cw : Continuous w)
    (hw : Integrable (fun z => w z ^ 2 * waveCurrent (profile ψ z) 0) (slab T))
    (m E : ℝ) :
    (2*m * (∫ z, w z * pseudoDensity (profile ψ z) ∂slab T))^2 ≤
      4 * (∫ z, w z ^ 2 * waveCurrent (profile ψ z) 0 ∂slab T) *
        ∫ z, scalarRemainder m E (profile ψ z) ∂slab T := by
  have hp := pseudo_moment_integrable hψ charge hT cw hw
  have he := scalarRemainder_integrable hψ charge hT m E
  have poly (r : ℝ) : 0 ≤ (∫ z, w z ^ 2 * waveCurrent (profile ψ z) 0 ∂slab T) * (r*r) +
      (2*m * (∫ z, w z * pseudoDensity (profile ψ z) ∂slab T)) * r +
      (∫ z, scalarRemainder m E (profile ψ z) ∂slab T) := by
    have hr : Integrable (fun z => w z ^ 2 * waveCurrent (profile ψ z) 0 * (r*r) +
        2*m * (w z * pseudoDensity (profile ψ z)) * r) (slab T) :=
      (hw.mul_const _).add ((hp.const_mul _).mul_const _)
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hw.mul_const _) ((hp.const_mul _).mul_const _),
      ← integral_add hr he]
    exact integral_nonneg (fun z => projected_nonneg _ _ _ _ _)
  have d := discrim_le_zero poly
  unfold discrim at d
  linarith only [d]

end Zitter.SelfField
