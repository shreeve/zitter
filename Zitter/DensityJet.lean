/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracInverse

/-!
# First derivatives of the local Dirac density matrix

The unnormalized matrix D = u u† contains the intensities and
relative phases. Its first derivatives determine a Dirac column
up to a real linear combination of the four potential columns.
Each derivative below is a real coordinate derivative as in the
definition of DiracMatrixA.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

/-- The local unnormalized density matrix, including all coherences. -/
def densityMatrix (u : Col) : M := Matrix.vecMulVec u (star u)

theorem densityMatrix_entry (u : Col) (i j : Fin 4) :
    densityMatrix u i j = coherence u i j := rfl

theorem densityMatrix_phase (u : Col) {r : ℂ} (hr : r * star r = 1) :
    densityMatrix (r • u) = densityMatrix u := by
  ext i j
  exact (coherence_phase u r hr i j).1

/-- Coordinate derivatives of the observed entries. The readout
is used on data supplied by an actual Dirac solution. -/
def densityJet (F : Spacetime → M) (x : Spacetime) (i : Fin 4) : M :=
  Matrix.of fun j k => deriv (fun s : ℝ => F (x + s • basis i) j k) 0

theorem densityJet_phase (ψ : Spinor) {r : Spacetime → ℂ} (hr : ∀ y, r y * star (r y) = 1) :
    (fun y => densityMatrix (r y • ψ y)) = densityMatrix ∘ ψ ∧
    densityJet (fun y => densityMatrix (r y • ψ y)) = densityJet (densityMatrix ∘ ψ) := by
  have e : (fun y => densityMatrix (r y • ψ y)) = densityMatrix ∘ ψ :=
    funext fun y => densityMatrix_phase _ (hr y)
  exact ⟨e, congrArg densityJet e⟩

theorem densityJet_value {i : Fin 4} {v : Col}
    (h : HasDerivAt (fun s : ℝ => ψ (x + s • basis i)) v 0) :
    densityJet (densityMatrix ∘ ψ) x i =
      Matrix.vecMulVec v (star (ψ x)) + Matrix.vecMulVec (ψ x) (star v) := by
  ext j k
  have g := ((hasDerivAt_pi.mp h j).mul (hasDerivAt_pi.mp h k).star).deriv
  simp only [zero_smul, add_zero] at g
  exact g

/-- Recover i times the derivative acting on the column up to a
real phase term by subtracting half the trace of the variation. -/
def centeredSlope (Z : M) : M :=
  Complex.I • (Z - (Z.trace / 2) • (1 : M))

private theorem outer_apply (u v w : Col) :
    (Matrix.vecMulVec u v).mulVec w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm (u i) (v ⬝ᵥ w)

private theorem real_norm_column (u : Col) : star u ⬝ᵥ u = (waveCurrent u 0 : ℂ) := by
  exact (Complex.conj_eq_iff_re.mp (Matrix.star_dotProduct u u).symm).symm

private theorem center_phase (z : ℂ) :
    Complex.I * (star z - (z + star z) / 2) = ↑z.im := by
  apply Complex.ext <;> simp

theorem centeredSlope_action (u v : Col) :
    (centeredSlope (Matrix.vecMulVec v (star u) + Matrix.vecMulVec u (star v))).mulVec u =
      waveCurrent u 0 • (Complex.I • v) + (star u ⬝ᵥ v).im • u := by
  rw [centeredSlope, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, outer_apply, outer_apply, Matrix.trace_add,
    Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm v, dotProduct_comm u,
    Matrix.star_dotProduct v u, real_norm_column, add_sub_assoc, ← sub_smul, smul_add,
    smul_smul, smul_smul, center_phase]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem density_trace (u : Col) (F : M) :
    (F * densityMatrix u).trace.re = columnPair u (F.mulVec u) := by
  rw [densityMatrix, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem density_column (u : Col) (L : M) (i : Fin 4) :
    (standardCoeffs i * (L * densityMatrix u)).trace.re =
      columnPair (L.mulVec u) ((standardCoeffs i).mulVec u) := by
  rw [← mul_assoc, density_trace, ← Matrix.mulVec_mulVec, ← coeff_adjoint, columnPair_swap]

/-- Contract all four centered slopes with the current matrices. -/
def densityOperator (Z : Fin 4 → M) : M :=
  ∑ i, currentMatrix i * centeredSlope (Z i)

/-- The coefficient of each current matrix contains both the
potential and a derivative of the otherwise arbitrary phase. -/
theorem densityOperator_action {D : Fin 4 → Col}
    (h : ∀ i, HasDerivAt (fun t : ℝ => ψ (x + t • basis i)) (D i) 0)
    (e : ∑ i, (currentMatrix i).mulVec (Complex.I • D i) = columnSource m (q • a x) (ψ x)) :
    (densityOperator (densityJet (densityMatrix ∘ ψ) x)).mulVec (ψ x) =
      columnSource (waveCurrent (ψ x) 0 * m)
        (fun i => waveCurrent (ψ x) 0 * (q • a x) i + η i * (star (ψ x) ⬝ᵥ D i).im) (ψ x) := by
  let ρ := waveCurrent (ψ x) 0
  let r := fun i => (star (ψ x) ⬝ᵥ D i).im
  let w : Spacetime := fun i => ρ * (q • a x) i + η i * r i
  change _ = columnSource (ρ * m) w (ψ x)
  have c (i) : η i * w i = ρ * (η i * (q • a x) i) + r i := by
    unfold w
    rw [mul_add, ← mul_assoc (η i) (η i), η_mul_self, one_mul, mul_left_comm]
  simp only [densityOperator, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec,
    fun i => densityJet_value (h i), centeredSlope_action, Matrix.mulVec_add,
    Matrix.mulVec_smul, Finset.sum_add_distrib]
  have g := congrArg (fun z : Col => ρ • z) e
  simp only [columnSource_expand, Matrix.mulVec_smul, Finset.smul_sum, smul_add, smul_smul] at g
  rw [columnSource_expand]
  simp only [c, add_smul, Finset.sum_add_distrib, ← add_assoc]
  exact congrArg (fun z : Col => z + ∑ i, r i • (currentMatrix i).mulVec (ψ x)) g

/-- A Dirac solution provides the first derivatives. Once the data
matrix is formed, neither the charge nor the potential is needed
to evaluate the left side on a representative column. -/
theorem densityOperator_source (eq : DiracMatrixA m 1 q a ψ) (x : Spacetime) :
    ∃ w : Spacetime,
      (densityOperator (densityJet (densityMatrix ∘ ψ) x)).mulVec (ψ x) =
        columnSource (waveCurrent (ψ x) 0 * m) w (ψ x) := by
  obtain ⟨D, h, e⟩ := dirac_column_iff.mp eq x
  exact ⟨_, densityOperator_action (a := a) (q := q) h e⟩

theorem zero_density_operator :
    densityMatrix 0 = 0 ∧ densityJet (fun _ => 0) = 0 ∧
    centeredSlope 0 = 0 ∧ densityOperator 0 = 0 := by
  have j : densityJet (fun _ => 0) = 0 := by
    funext x i
    ext k l
    simp [densityJet]
  simp [densityMatrix, j, centeredSlope, densityOperator]

end Zitter.SelfField
