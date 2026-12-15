/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleDecay
import Zitter.ChargeGap

/-!
# Matching finite-time tests without prescribing a time scale

The integrated field energy, trace gap and the squared action in
mass units match when the observation interval is also rescaled.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r : ℝ}

theorem dilate_spatialAction (hψ : Differentiable ℝ ψ) (q r : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction q (dilatePotential r a) (dilateWave r ψ) x =
      (r * Real.sqrt r * r) • spatialAction q a ψ (r • x) := by
  simp only [spatialAction, dilate_kinetic hψ, Matrix.mulVec_smul, ← Finset.smul_sum, smul_neg]

theorem dilate_action (hψ : Differentiable ℝ ψ) (hr : 0 < r) (q : ℝ) (a : Pot) (P : ℝ) :
    let g := actionDensity q (dilatePotential r a) (dilateWave r ψ)
    (Integrable g (slab P) ↔ Integrable (actionDensity q a ψ) (slab (r*P))) ∧
    (∫ z, g z ∂slab P) = r * ∫ z, actionDensity q a ψ z ∂slab (r*P) := by
  apply dilate_slab hr hr.ne'
  intro z
  simp only [actionDensity, profile, dilate_spatialAction hψ, current_smul,
    smul_slice, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    mul_pow, Real.sq_sqrt hr.le]
  ring

/-- Any uniform bound expressed as a multiple of m² is preserved. -/
theorem dilate_action_bound (hψ : Differentiable ℝ ψ) (hr : 0 < r) {L : ℝ}
    (bound : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * m^2 * P)
    (P : ℝ) (hp : 0 < P) :
    let g := actionDensity q (dilatePotential r a) (dilateWave r ψ)
    Integrable g (slab P) ∧ (∫ z, g z ∂slab P) ≤ L * (r*m)^2 * P := by
  obtain ⟨hi, b⟩ := bound (r*P) (mul_pos hr hp)
  obtain ⟨i, w⟩ := dilate_action hψ hr q a P
  refine ⟨i.mpr hi, w.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_left b hr.le).trans_eq (by ring)

/-- The integral of field energy over matched time intervals is invariant. -/
theorem dilate_field_integral (ha : Differentiable ℝ a) (hr : 0 < r) (P : ℝ) :
    (∫ z, fieldDensity (dilatePotential r a) z ∂slab P) =
      ∫ z, fieldDensity a z ∂slab (r*P) := by
  rw [← one_mul (∫ z, fieldDensity a z ∂slab (r*P))]
  refine (dilate_slab (f := fieldDensity a) hr one_ne_zero ?_ P).2
  intro z
  rw [fieldDensity, dilate_radiation ha, smul_slice, mul_one]
  rfl

theorem dilate_traceGap (hr : 0 < r) (m E : ℝ) (ψ : Spinor) (P : ℝ) :
    traceGap (r*m) (r*E) (dilateWave r ψ) P = traceGap m E ψ (r*P) := by
  have s (z : ℝ × Space) : scalarDensity (profile (dilateWave r ψ) z) =
      r ^ 4 * r⁻¹ * scalarDensity (profile ψ (r • z)) := by
    simp only [profile, dilateWave, smul_slice, scalarDensity, star_smul, star_trivial,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.smul_re,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hr.le]
  have h := (dilate_slab (f := fun z => scalarDensity (profile ψ z)) hr
    (inv_ne_zero hr.ne') s P).2
  rw [traceGap, traceGap, h]
  congr 1
  field_simp

end Zitter.SelfField
