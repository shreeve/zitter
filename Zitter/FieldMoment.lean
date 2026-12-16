/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MomentCeiling

/-!
# The magnetic moment bound for the stationary profile

This combines the matrix anticommutator, the integration-by-parts test,
the two Coulomb potentials, antisymmetrization, Fierz and the stationary
bounds. The direction of the chosen z axis is arbitrary.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle PositiveRing MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

theorem current3_sq (u : Column) : ‖current3 u‖^2 = spatialSq u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- The normalized magnetic moment about the chosen axis, in units
|q|/(2m). The mean angular projection has magnitude at most 1/2. With
μ = ρ dx, u and D are the spinor and its derivative divided by √ρ off
the nodes. The tied hypotheses are the stationary balance including the
pair estimate, the scalar β moment, the stationary matrix equation, its
integration-by-parts test on Zψ, and the two static potential formulas.
No magnetic correction, assumed spin polarization, or axial symmetry
is supplied to this theorem. -/
theorem Balance.field_moment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ b t v : H} {m g ω J : ℝ} (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 < g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (μ : Measure Space) [IsProbabilityMeasure μ] (u : Space → Column)
    (D : Space → Fin 3 → Column) (φ : Space → ℝ) (a : Space → Space)
    (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (eq : ∀ᵐ x ∂μ, staticHamiltonian m g (φ x) (a x) (u x) (D x) = ω • u x)
    (hs : Integrable (fun x => scalarDensity (u x)) μ)
    (scalar : (∫ x, scalarDensity (u x) ∂μ) = ⟪ψ, b⟫)
    (hj : Integrable (fun x => current3 (u x)) μ)
    (hsq : Integrable (fun x => ‖current3 (u x)‖ ^ 2) μ)
    (hM : Integrable (fun x => crossZ x (current3 (u x))) μ)
    (hL : Integrable (fun x => (star (u x) ⬝ᵥ orbitalZ x (D x)).re) μ)
    (hS : Integrable (fun x => (star (u x) ⬝ᵥ sigmaZ (u x)).re) μ)
    (hC : Integrable (fun x => φ x * crossZ x (current3 (u x)) - crossZ x (a x)) μ)
    (angular : (∫ x, (star (u x) ⬝ᵥ orbitalZ x (D x)).re ∂μ) +
      (∫ x, (star (u x) ⬝ᵥ sigmaZ (u x)).re ∂μ) / 2 = J)
    (spinHalf : |J| ≤ 1 / 2)
    (symm : (∫ x, (star (u x) ⬝ᵥ staticHamiltonian m g (φ x) (a x)
      (momentZ x (u x)) (momentDerivative x (u x) (D x))).re ∂μ) =
      ω * ∫ x, crossZ x (current3 (u x)) ∂μ)
    (ha : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖⁻¹ • current3 (u y)) μ)
    (he : Integrable (fun z => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (current3 (u z.1))) (μ.prod μ))
    (hb : Integrable (fun z => ‖z.1 - z.2‖⁻¹ * crossZ z.1 (current3 (u z.2))) (μ.prod μ))
    (electric : ∀ᵐ x ∂μ, φ x = ∫ y, ‖x - y‖⁻¹ ∂μ)
    (magnetic : ∀ᵐ x ∂μ, a x = ∫ y, ‖x - y‖⁻¹ • current3 (u y) ∂μ) :
    m * |∫ x, crossZ x (current3 (u x)) ∂μ| < 1 + g^2/2 := by
  have M := moment_identity μ u D φ a hu eq hM hL hS hC rfl angular symm
  have C := moment_cancellation μ φ a (fun x => current3 (u x)) hj hsq ha he hb electric magnetic
  simp only [current3_sq] at C hsq
  have F := speed_defect μ u hu hs hsq scalar
  exact (d.moment_ceiling hm h0 hg pair spinHalf (spin_average μ u hu) (C.trans F) M).2.1

/-- A conservative comparison to an input moment in Bohr magnetons.
The measured value exceeds 1.00115. Even the weaker 1.00115 threshold
is more than 43 times the maximum allowed excess above one. -/
theorem anomaly_comparison {g observed : ℝ} (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (obs : 100115 / 100000 ≤ observed) :
    43 * (g^2/2) < observed - 1 := by
  linarith [pow_le_pow_left₀ h0 hg 2]

end Zitter.SelfField
