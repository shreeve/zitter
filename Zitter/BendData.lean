/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BentColumn

/-!
# What a tilted column measures

The change in spin direction need not be a current. The real
spin direction and imaginary lower amplitude force all three
spatial components of the number current to vanish.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m c s f g b k t u v r X Y Z T h d : ℝ} {x : Spacetime} {y : Space}

/-- Unit column with chiral angle t and Pauli angle h. -/
def bendUnit (t h : ℝ) := bendColumn (cos t) (sin t) (cos h) (sin h)

theorem bend_density (t h r : ℝ) :
    waveCurrent (r • bendUnit t h) 0 = r ^ 2 := by
  have e (a b d e : ℝ) :
      waveCurrent (bendColumn a b d e) 0 = (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) := by
    simp [waveCurrent, bendColumn, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
    ring
  rw [current_smul, Pi.smul_apply, smul_eq_mul, bendUnit, e, cos_sq_add_sin_sq, cos_sq_add_sin_sq,
    mul_one, mul_one]

theorem bend_rest (t h r : ℝ) (i : Fin 3) :
    waveCurrent (r • bendUnit t h) i.succ = 0 := by
  rw [current_smul, Pi.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  fin_cases i <;>
    simp [bendUnit, bendColumn, waveCurrent, A, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  ring

private theorem bend_axial_raw (f g c s r : ℝ) :
    axialCurrent (r • bendColumn f g c s) 3 = r ^ 2 * (f ^ 2 + g ^ 2) * (c ^ 2 - s ^ 2) ∧
    axialCurrent (r • bendColumn f g c s) 1 = r ^ 2 * (f ^ 2 + g ^ 2) * (2 * s * c) ∧
    pseudoDensity (r • bendColumn f g c s) = r ^ 2 * (2 * g * f) * (c ^ 2 + s ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [axialCurrent, axialMatrix, columnPair, pseudoDensity, bendColumn,
    chiralityMatrix, current_entries, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem bend_axial (t h r : ℝ) :
    axialCurrent (r • bendUnit t h) 3 = r ^ 2 * cos (2 * h) ∧
    axialCurrent (r • bendUnit t h) 1 = r ^ 2 * sin (2 * h) ∧
    pseudoDensity (r • bendUnit t h) = r ^ 2 * sin (2 * t) := by
  simpa only [bendUnit, cos_two_mul', sin_two_mul, cos_sq_add_sin_sq, mul_one] using
    bend_axial_raw (cos t) (sin t) (cos h) (sin h) r

theorem bendColumn_examples :
    bendUnit 0 0 = ![1,0,0,0] ∧ bendUnit 0 (π / 2) = ![0,1,0,0] ∧
    bendField 1 1 0 1 0 0 0 0 0 0 0 = -1 ∧ bendField 1 0 1 1 0 0 0 0 0 0 0 = 1 ∧
    bendDerivative 1 0 1 0 1 0 0 0 0 0 = 0 ∧
    bendDerivative 1 0 1 0 1 0 0 0 0 1 = ![1,0,0,0] := by
  norm_num [bendUnit, bendColumn, bendField, bendDerivative, basis]

end Zitter.SelfField
