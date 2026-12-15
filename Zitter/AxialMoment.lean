/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StaticPotential

/-!
# The z component of the stationary Dirac current moment

Use ħ = c = 1. Z = x α₂ − y α₁ and Σ₃ = −i α₁ α₂. The anticommutator
of Z with the Dirac Hamiltonian relates the magnetic moment to the canonical
angular momentum, polarization, and two terms involving the static potential.
The spin term comes from differentiating the coordinate factors in Z.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- z component of a cross product. -/
def crossZ (x y : Space) : ℝ := x 0 * y 1 - x 1 * y 0

/-- Twice the spin projection. -/
def sigmaZ (u : Column) : Column := ![u 0, -u 1, u 2, -u 3]

/-- Current moment operator about the z axis, before the factor q/2. -/
def momentZ (x : Space) (u : Column) : Column :=
  x 0 • (A 1).mulVec u - x 1 • (A 0).mulVec u

/-- Canonical orbital angular momentum at a given spatial derivative D. -/
def orbitalZ (x : Space) (D : Fin 3 → Column) : Column :=
  (-Complex.I) • (x 0 • D 1 - x 1 • D 0)

/-- Product rule applied to the current moment operator. -/
def momentDerivative (x : Space) (u : Column) (D : Fin 3 → Column) (i : Fin 3) : Column :=
  momentZ x (D i) + ![(A 1).mulVec u, -(A 0).mulVec u, 0] i

/-- Stationary matrix Hamiltonian at a given spinor and its first derivatives.
The coupling g is q²/(4π), the factor in front of the Coulomb integral. -/
def staticHamiltonian (m g φ : ℝ) (a : Space) (u : Column) (D : Fin 3 → Column) : Column :=
  (-Complex.I) • (∑ i : Fin 3, (A i).mulVec (D i)) +
    m • CorrelationCircle.B.mulVec u + g • staticAction φ a u

theorem moment_current (x : Space) (u : Column) :
    (star u ⬝ᵥ momentZ x u).re = crossZ x (current3 u) := by
  simp [momentZ, crossZ, current3, waveCurrent, dotProduct_sub, dotProduct_smul]

theorem sigmaZ_bound (u : Column) :
    |(star u ⬝ᵥ sigmaZ u).re| ≤ waveCurrent u 0 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, sigmaZ, Fin.isValue, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, Matrix.cons_val, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.neg_re,
    neg_add_rev, waveCurrent]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u 0).re, sq_nonneg (u 0).im, sq_nonneg (u 1).re,
    sq_nonneg (u 1).im, sq_nonneg (u 2).re, sq_nonneg (u 2).im, sq_nonneg (u 3).re,
    sq_nonneg (u 3).im]

/-- Spin-up and spin-down test columns attain both signs of the bound. -/
theorem sigmaZ_examples :
    (star spinUp ⬝ᵥ sigmaZ spinUp).re = 1 ∧
    (star ![0, 1, 0, 0] ⬝ᵥ sigmaZ ![0, 1, 0, 0]).re = -1 := by
  norm_num [spinUp, sigmaZ, dotProduct, Fin.sum_univ_four]

set_option maxHeartbeats 3200000 in
-- Expand the 4 by 4 matrices and compare the four components of the operator.
/-- The anticommutator contains no bare mass term and no unevaluated
derivative of the spinor outside Lz. All variables are independent here. -/
theorem moment_anticommutator (m g φ : ℝ) (a x : Space) (u : Column)
    (D : Fin 3 → Column) :
    staticHamiltonian m g φ a (momentZ x u) (momentDerivative x u D) +
      momentZ x (staticHamiltonian m g φ a u D) =
    (2:ℝ) • (orbitalZ x D + sigmaZ u +
      g • (φ • momentZ x u - crossZ x a • u)) := by
  funext i
  fin_cases i <;>
    simp [Matrix.vecHead, Matrix.vecTail, staticHamiltonian, momentZ, momentDerivative,
      orbitalZ, sigmaZ, staticAction, crossZ, A, CorrelationCircle.B, standardCoeffs,
      dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Complex.real_smul]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Local version of the angular test on a normalized column. D is the
derivative of the original column divided by its amplitude. -/
theorem moment_point {m g φ ω : ℝ} {a : Space} {u : Column} {D : Fin 3 → Column}
    (x : Space) (hu : waveCurrent u 0 = 1) (eq : staticHamiltonian m g φ a u D = ω • u) :
    (star u ⬝ᵥ staticHamiltonian m g φ a (momentZ x u) (momentDerivative x u D)).re +
      ω * crossZ x (current3 u) =
    2 * ((star u ⬝ᵥ orbitalZ x D).re + (star u ⬝ᵥ sigmaZ u).re +
      g * (φ * crossZ x (current3 u) - crossZ x a)) := by
  have e := moment_anticommutator m g φ a x u D
  have hz : momentZ x (ω • u) = ω • momentZ x u := by
    rw [momentZ, momentZ, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub,
      smul_comm (x 0) ω, smul_comm (x 1) ω]
  rw [eq, hz] at e
  change (star u ⬝ᵥ u).re = 1 at hu
  simpa only [dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, moment_current, hu, mul_one] using
    congrArg (fun z => (star u ⬝ᵥ z).re) e

private theorem integrated_test (μ : Measure Space) {L S M C : Space → ℝ}
    (hL : Integrable L μ) (hS : Integrable S μ) (hM : Integrable M μ) (hC : Integrable C μ)
    (g ω : ℝ) :
    (∫ x, 2 * (L x + S x + g * C x) - ω * M x ∂μ) =
    2 * ((∫ x, L x ∂μ) + (∫ x, S x ∂μ) + g * ∫ x, C x ∂μ) - ω * ∫ x, M x ∂μ := by
  erw [integral_sub (((hL.add hS).add (hC.const_mul g)).const_mul 2) (hM.const_mul ω),
    integral_const_mul, integral_add (hL.add hS) (hC.const_mul g), integral_add hL hS,
    integral_const_mul, integral_const_mul]

/-- Integrated magnetic moment formula. J is the canonical projection of
orbital angular momentum plus spin, s is twice the spin projection. symm is
the integration-by-parts test of the Hamiltonian on Zψ. No common orbital
shape, spin polarization or axial symmetry is assumed. -/
theorem moment_identity (μ : Measure Space) (u : Space → Column)
    (D : Space → Fin 3 → Column) (φ : Space → ℝ) (a : Space → Space) {ω m g J s : ℝ}
    (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (eq : ∀ᵐ x ∂μ, staticHamiltonian m g (φ x) (a x) (u x) (D x) = ω • u x)
    (hM : Integrable (fun x => crossZ x (current3 (u x))) μ)
    (hL : Integrable (fun x => (star (u x) ⬝ᵥ orbitalZ x (D x)).re) μ)
    (hS : Integrable (fun x => (star (u x) ⬝ᵥ sigmaZ (u x)).re) μ)
    (hC : Integrable (fun x => φ x * crossZ x (current3 (u x)) - crossZ x (a x)) μ)
    (spin : (∫ x, (star (u x) ⬝ᵥ sigmaZ (u x)).re ∂μ) = s)
    (angular : (∫ x, (star (u x) ⬝ᵥ orbitalZ x (D x)).re ∂μ) + s / 2 = J)
    (symm : (∫ x, (star (u x) ⬝ᵥ staticHamiltonian m g (φ x) (a x)
      (momentZ x (u x)) (momentDerivative x (u x) (D x))).re ∂μ) =
      ω * ∫ x, crossZ x (current3 (u x)) ∂μ) :
    ω * (∫ x, crossZ x (current3 (u x)) ∂μ) =
      J + s/2 + g * ∫ x, φ x * crossZ x (current3 (u x)) - crossZ x (a x) ∂μ := by
  have h : (∫ x, (star (u x) ⬝ᵥ staticHamiltonian m g (φ x) (a x)
        (momentZ x (u x)) (momentDerivative x (u x) (D x))).re ∂μ) =
      ∫ x, 2 * ((star (u x) ⬝ᵥ orbitalZ x (D x)).re + (star (u x) ⬝ᵥ sigmaZ (u x)).re +
        g * (φ x * crossZ x (current3 (u x)) - crossZ x (a x))) -
        ω * crossZ x (current3 (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hu, eq] with x hx he
    exact eq_sub_of_add_eq (moment_point x hx he)
  rw [symm, integrated_test μ hL hS hM hC g ω, spin] at h
  linarith

/-- Polarization is bounded in magnitude by one in every normalized state. -/
theorem spin_average (μ : Measure Space) [IsProbabilityMeasure μ] (u : Space → Column)
    (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1) :
    |∫ x, (star (u x) ⬝ᵥ sigmaZ (u x)).re ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) (1:ℝ))
    (f := fun x => (star (u x) ⬝ᵥ sigmaZ (u x)).re) (by
      filter_upwards [hu] with x hx
      rw [Real.norm_eq_abs]
      exact (sigmaZ_bound _).trans_eq hx)
  simpa using h

end Zitter.SelfField
