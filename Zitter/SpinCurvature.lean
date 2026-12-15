/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialMomentum

/-!
# The spin contribution to a magnetic kinetic energy

The sign of each spin projection is defined here by iαᵢαⱼ, paired
with Fⱼᵢ. Reversing both index orders gives the same contribution.
The length bound follows from an exact determinant identity on
the four components, including at nodes of a wave.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

/-- The signed expectation of iαᵢαⱼ, with no normalization. -/
def planeSpin (i j : Fin 3) (u : Col) : ℝ :=
  columnPair u ((A i * A j).mulVec (Complex.I • u))

set_option maxHeartbeats 1700000 in
-- Expand all three matrix products before comparing quartic polynomials.
/-- The squared spin length falls short of the squared density by
four times the squared modulus of a two-by-two determinant. -/
theorem planeSpin_identity (u : Col) :
    planeSpin 1 2 u ^ 2 + planeSpin 2 0 u ^ 2 + planeSpin 0 1 u ^ 2 +
      4*‖u 0 * u 3 - u 1 * u 2‖^2 = waveCurrent u 0 ^ 2 := by
  rw [Complex.sq_norm]
  simp [planeSpin, columnPair, A, standardCoeffs, Matrix.mulVec, Matrix.mul_apply, waveCurrent,
    dotProduct, Fin.sum_univ_four, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem planeSpin_examples :
    planeSpin 0 1 spinUp = -1 ∧ planeSpin 0 1 ![0, 1, 0, 0] = 1 ∧
    let u : Col := ![1, 0, 0, 1]
    waveCurrent u 0 = 2 ∧ planeSpin 1 2 u = 0 ∧ planeSpin 2 0 u = 0 ∧ planeSpin 0 1 u = 0 := by
  norm_num [planeSpin, columnPair, A, standardCoeffs, Matrix.mulVec, Matrix.mul_apply, waveCurrent,
    dotProduct, Fin.sum_univ_four, spinUp]

/-- The signed magnetic term in the integrated Pauli identity.
The three summands correspond to the planes 23, 31 and 12. -/
def pauliCorrection (q : ℝ) (a : Pot) (ψ : Spinor) (z : Spacetime) : ℝ :=
  q * strength a 3 2 z * planeSpin 1 2 (ψ z) +
  q * strength a 1 3 z * planeSpin 2 0 (ψ z) +
  q * strength a 2 1 z * planeSpin 0 1 (ψ z)

theorem pauliCorrection_bound (q : ℝ) (a : Pot) (ψ : Spinor) (z : Spacetime) :
    pauliCorrection q a ψ z ^ 2 ≤
      2*q^2 * radiationStress a 0 0 z * waveCurrent (ψ z) 0 ^ 2 := by
  let f : Fin 3 → ℝ := ![strength a 3 2 z, strength a 1 3 z, strength a 2 1 z]
  let s : Fin 3 → ℝ :=
    ![planeSpin 1 2 (ψ z), planeSpin 2 0 (ψ z), planeSpin 0 1 (ψ z)]
  have spin : ∑ i, s i ^ 2 ≤ waveCurrent (ψ z) 0 ^ 2 := by
    rw [Fin.sum_univ_three, ← planeSpin_identity]
    exact le_add_of_nonneg_right (by positivity)
  have field : ∑ i, f i ^ 2 ≤ 2 * radiationStress a 0 0 z := by
    rw [radiation_energy, Fin.sum_univ_three]
    change strength a 3 2 z ^ 2 + strength a 1 3 z ^ 2 + strength a 2 1 z ^ 2 ≤ _
    rw [strength_swap a 3 2, strength_swap a 1 3, strength_swap a 2 1, neg_sq, neg_sq, neg_sq]
    linarith only [sq_nonneg (strength a 1 0 z), sq_nonneg (strength a 2 0 z),
      sq_nonneg (strength a 3 0 z)]
  have e : pauliCorrection q a ψ z = q * ∑ i, f i * s i := by
    simp only [pauliCorrection, Fin.sum_univ_three, f, s, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, mul_pow]
  have w := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f s).trans
    (mul_le_mul field spin (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans field))
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg q)]


/-- A linear vector potential gives either sign of the correction
at the same charge, by changing the spin. A zero field gives zero. -/
theorem pauliCorrection_examples (z : Spacetime) :
    (∃ a : Pot, pauliCorrection 1 a (fun _ => spinUp) z = -1 ∧
      pauliCorrection 1 a (fun _ => ![0, 1, 0, 0]) z = 1) ∧
    pauliCorrection 1 (fun _ => 0) (fun _ => spinUp) z = 0 := by
  let a : Pot := fun x => x 1 • basis 2
  have e (i) : firstD a i z = (basis i 1) • basis 2 := by
    let c : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have h := (c.hasFDerivAt (x := z)).smul_const (basis 2)
    unfold firstD a
    erw [h.fderiv]
    rfl
  refine ⟨⟨a, ?_, ?_⟩, ?_⟩ <;> simp only [pauliCorrection, strength, e] <;>
    norm_num [basis,
    planeSpin_examples.1, planeSpin_examples.2.1, η, Pi.single_apply, firstD]

end Zitter.SelfField
