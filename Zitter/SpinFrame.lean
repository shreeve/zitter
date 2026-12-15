/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfField

/-!
# Pauli spin in a frame adapted to the Hopf field

The same two by two matrix acts on both halves of the Dirac
column. The frame T = 1 − i σ·x is intentionally unnormalized.
It diagonalizes spin in the direction N and differentiates to a
constant matrix.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

/-- Three Pauli matrices, acting on both halves of a Dirac column. -/
def blockSpin : Fin 3 → M :=
  ![!![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0],
    !![0,-Complex.I,0,0; Complex.I,0,0,0; 0,0,0,-Complex.I; 0,0,Complex.I,0],
    !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]]

/-- Multiply a column by this matrix to read the two local spin
directions. The inverse is the frame at −x divided by 1 + r². -/
def spinFrame (x : Spacetime) : M :=
  let p := 1 - Complex.I * x 3
  let n := 1 + Complex.I * x 3
  let u := -(Complex.I * x 1) - x 2
  let v := -(Complex.I * x 1) + x 2
  !![p,u,0,0; v,n,0,0; 0,0,p,u; 0,0,v,n]

theorem spinFrame_examples :
    spinFrame 0 = 1 ∧ spinFrame (basis 3) ≠ 1 ∧
    blockSpin 2 0 0 = 1 ∧ blockSpin 2 1 1 = -1 := by
  refine ⟨?_,?_,rfl,rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFrame]
  intro h
  have u := congrArg (fun r : M => (r 0 0).im) h
  norm_num [spinFrame, basis] at u

theorem spinFrame_neg (x : Spacetime) :
    spinFrame (-x) * spinFrame x = lossDen x • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinFrame, Matrix.mul_apply, Fin.sum_univ_four, lossDen, sq,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem spinFrame_inv (x : Spacetime) :
    spinFrame x * spinFrame (-x) = lossDen x • (1 : M) := by
  simpa [lossDen] using spinFrame_neg (-x)

theorem spinFrame_adjoint (x : Spacetime) :
    (spinFrame x).conjTranspose = spinFrame (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinFrame] <;> ring

theorem spinFrame_density (x : Spacetime) (u : Col) :
    waveCurrent ((spinFrame x).mulVec u) 0 = lossDen x * waveCurrent u 0 := by
  rw [← columnPair_self, columnPair, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    spinFrame_adjoint, Matrix.mulVec_mulVec, spinFrame_neg, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, Complex.smul_re]
  rfl

theorem spinFrame_shift (x : Spacetime) (i : Fin 3) (s : ℝ) :
    spinFrame (x + s • basis i.succ) = spinFrame x + s • (-Complex.I) • blockSpin i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [spinFrame, blockSpin, basis, Complex.real_smul] <;> ring

theorem spin_products :
    A 1 * A 2 = Complex.I • blockSpin 0 ∧
    A 2 * A 0 = Complex.I • blockSpin 1 ∧
    A 0 * A 1 = Complex.I • blockSpin 2 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A, standardCoeffs, blockSpin, Matrix.mul_apply, Fin.sum_univ_four]

end Zitter.SelfField
