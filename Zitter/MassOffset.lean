/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossReadout

/-!
# A normalized spinor with every mass in one electromagnetic field

The scalar potential may differ by a constant. This is allowed for
an unspecified real external potential. The electromagnetic tensor
then agrees, while the potential itself changes. No Maxwell source
condition or convention at spatial infinity is imposed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

/-- Adding a uniform constant to the scalar potential leaves the field
tensor unchanged. -/
theorem strength_offset (ha : Differentiable ℝ a) (d : ℝ) :
    strength (fun y => a y + d • basis 0) = strength a := by
  have e (i : Fin 4) (x : Spacetime) :
      firstD (fun y => a y + d • basis 0) i x = firstD a i x := by
    apply (first_line (ha.add_const _) x i).unique
    exact (first_line ha x i).add_const _
  funext i j x
  rw [strength, strength, e, e]

/-- On the upper sector βψ = ψ the change in rest energy is
compensated exactly by a constant electrostatic offset. -/
theorem upper_mass_offset (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (hu : ∀ y, β₀.mulVec (ψ y) = ψ y) (hq : q ≠ 0) (n : ℝ) :
    DiracMatrixA n 1 q (fun y => a y + ((m - n) / q) • basis 0) ψ := by
  apply dirac_of_spatialAction hψ
  intro y
  have e (i : Fin 3) :
      kineticColumn q (fun z => a z + ((m - n) / q) • basis 0) ψ i.succ y =
      kineticColumn q a ψ i.succ y := by
    simp [kineticColumn, basis, Fin.succ_ne_zero]
  simp only [spatialAction, e]
  rw [← spatialAction, spatialAction_time eq hψ, hu, kineticColumn, kineticColumn,
    show η 0 = 1 by rfl, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show basis 0 0 = 1 by simp [basis], mul_one, mul_add, mul_div_cancel₀ _ hq]
  module

/-- Fix a frequency m and a nonzero coupling q. One and the same
nowhere-zero, unit-charge wave, including its phase, solves the
Dirac equation for every real mass n. All the prescribed fields
have the same strength tensor. -/
theorem one_spinor_all_masses (hq : q ≠ 0) (m : ℝ) :
    let φ := lossWave m ((π : ℂ)⁻¹) 0
    ContDiff ℝ 2 φ ∧ (∀ t, chargeAt φ t = 1) ∧ (∀ y, 0 < waveCurrent (φ y) 0) ∧
      ∀ n : ℝ, let b := fun y => lossPotential q y + ((m - n) / q) • basis 0
               ContDiff ℝ 2 b ∧ strength b = strength (lossPotential q) ∧
               DiracMatrixA n 1 q b φ ∧ (b = lossPotential q ↔ n = m) := by
  intro φ
  obtain ⟨eq, ch, _⟩ := silent_loss_mode hq m
  have smooth : ContDiff ℝ 2 φ := lossWave_smooth _ _ _
  have ha := lossPotential_smooth hq
  have upper (y) : β₀.mulVec (φ y) = φ y := by
    funext j
    fin_cases j <;> simp [φ, lossWave, lossSeed, β₀, CorrelationCircle.B, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨smooth, ch, fun y => ?_, fun n => ⟨ha.add contDiff_const,
    strength_offset (ha.differentiable (by decide)) _,
    upper_mass_offset eq (smooth.differentiable (by decide)) upper hq n, ?_⟩⟩
  · unfold φ
    rw [loss_density, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
    have p := lossDen_pos y
    positivity
  · constructor
    · intro h
      have f := congrFun (congrFun h 0) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show basis 0 0 = 1 by simp [basis],
        mul_one, add_eq_left] at f
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp f).resolve_right hq)).symm
    · rintro rfl
      simp

end Zitter.SelfField
