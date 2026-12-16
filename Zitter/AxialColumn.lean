/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CoherenceMass
import Zitter.ScaleObservables

/-!
# Axial current and signed pseudoscalar from the measured density matrix

In this representation the spatial alpha matrices are minus the
off-diagonal Pauli blocks. With H = γ⁵ the spatial part of the axial
current is twice the intrinsic spin, and P = Im(u† H β u) is the
signed quantity squared in the matrix Fierz identity.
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

/-- γ⁵ for the project's standard column convention. -/
def chiralityMatrix : M :=
  !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The four Hermitian matrices for the axial current. -/
def axialMatrix (i : Fin 4) : M := chiralityMatrix * currentMatrix i

/-- The axial current of a commuting complex column. -/
def axialCurrent (u : Col) (i : Fin 4) : ℝ := columnPair u ((axialMatrix i).mulVec u)

/-- Signed pseudoscalar from the overlap of the upper and lower pairs. -/
def pseudoDensity (u : Col) : ℝ := 2 * (star (u 0) * u 2 + star (u 1) * u 3).im

theorem axial_adjoint (i : Fin 4) (u v : Col) :
    star ((axialMatrix i).mulVec u) ⬝ᵥ v = star u ⬝ᵥ (axialMatrix i).mulVec v := by
  rw [axialMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, current_entries]
  fin_cases i <;> simp [chiralityMatrix, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.one_apply] <;> ring

theorem axial_involution (i : Fin 4) (u : Col) :
    (axialMatrix i).mulVec ((axialMatrix i).mulVec u) = u := by
  simp only [axialMatrix, ← Matrix.mulVec_mulVec, current_entries]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [chiralityMatrix, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.one_apply, ← mul_assoc]

theorem axial_le_density (u : Col) (i : Fin 4) :
    |axialCurrent u i| ≤ waveCurrent u 0 := by
  have h := columnPair_bound u ((axialMatrix i).mulVec u)
  have e : waveCurrent ((axialMatrix i).mulVec u) 0 = waveCurrent u 0 := by
    rw [← columnPair_self, columnPair, axial_adjoint, axial_involution]
    rfl
  rw [e, ← two_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num)

theorem pseudo_le_density (u : Col) : |pseudoDensity u| ≤ waveCurrent u 0 := by
  have e := current_square u
  rw [Q_apply] at e
  rw [← sq_le_sq₀ (abs_nonneg _) (density_nonneg _), sq_abs, pseudoDensity]
  linarith [sq_nonneg (waveCurrent u 1), sq_nonneg (waveCurrent u 2),
    sq_nonneg (waveCurrent u 3), sq_nonneg (scalarDensity u)]

theorem chirality_beta (u : Col) :
    (star u ⬝ᵥ chiralityMatrix.mulVec (β₀.mulVec u)).im = pseudoDensity u := by
  simp [pseudoDensity, chiralityMatrix, β₀, CorrelationCircle.B, standardCoeffs,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.mul_im]
  ring

theorem axial_trace (u : Col) (i : Fin 4) :
    (axialMatrix i * densityMatrix u).trace.re = axialCurrent u i :=
  density_trace u (axialMatrix i)

theorem pseudo_trace (u : Col) :
    (chiralityMatrix * β₀ * densityMatrix u).trace.im = pseudoDensity u := by
  rw [densityMatrix, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.mulVec_mulVec, chirality_beta]

theorem axial_z (u : Col) : axialCurrent u 3 = 2 * spinProjection u := by
  have e : (axialMatrix 3).mulVec u = sigmaZ u := by
    rw [axialMatrix, ← Matrix.mulVec_mulVec, current_entries]
    funext i
    fin_cases i <;> simp [chiralityMatrix, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, sigmaZ]
  rw [axialCurrent, e, columnPair, spinProjection]
  ring

theorem axial_examples :
    pseudoDensity ![1,0,Complex.I,0] = 2 ∧ pseudoDensity ![1,0,1,0] = 0 ∧
    axialCurrent ![1,0,1,0] 0 = -2 ∧ axialCurrent ![1,0,0,0] 0 = 0 ∧
    axialCurrent ![1,0,0,0] 3 = 1 ∧ axialCurrent ![0,1,0,0] 3 = -1 := by
  norm_num [pseudoDensity, axial_z, spinProjection, sigmaZ, axialCurrent, axialMatrix,
    current_entries, ← Matrix.mulVec_mulVec, chiralityMatrix, columnPair, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Matrix.one_apply, A, standardCoeffs]

theorem smooth_axial (k : WithTop ℕ∞) (i : Fin 4) :
    ContDiff ℝ k (fun v : Col => axialCurrent v i) := by
  apply Complex.reCLM.contDiff.comp (f := fun v : Col => star v ⬝ᵥ (axialMatrix i).mulVec v)
  unfold Matrix.mulVec dotProduct
  have hs (j : Fin 4) : ContDiff ℝ k (fun v : Col => star v j) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)
  fun_prop

theorem smooth_pseudo (k : WithTop ℕ∞) : ContDiff ℝ k pseudoDensity := by
  have hs (j : Fin 4) : ContDiff ℝ k (fun v : Col => star (v j)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) j)
  unfold pseudoDensity
  apply contDiff_const.mul
  apply Complex.imCLM.contDiff.comp (f := fun u : Col => star (u 0) * u 2 + star (u 1) * u 3)
  fun_prop

end Zitter.SelfField
