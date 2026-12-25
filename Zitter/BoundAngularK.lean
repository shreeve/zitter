/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularContraction

/-!
# The Dirac angular operator in each of the two sectors
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

/-- Sigma dot L, written by contracting two Cartesian Clifford actions. -/
def spinOrbitAction (x : Position) (D : Fin 3 → Column) : Column :=
  radialAction x D - slash x (∑ i, (A i).mulVec (D i))

/-- The Dirac angular operator K = -beta (Sigma dot L + 1). -/
def angularK (x : Position) (u : Column) (D : Fin 3 → Column) :=
  -CorrelationCircle.B.mulVec (spinOrbitAction x D + u)

def sigmaX (u : Column) : Column := ![u 1,u 0,u 3,u 2]
def sigmaY (u : Column) : Column :=
  ![-Complex.I * u 1,Complex.I * u 0,-Complex.I * u 3,Complex.I * u 2]

set_option maxHeartbeats 1200000 in
-- Multiply the four-by-four matrices in all three Cartesian directions.
/-- Check the contraction directly against the three Cartesian generators
of orbital angular momentum and the diagonal Pauli blocks. -/
theorem spinOrbit_action (x : Position) (D : Fin 3 → Column) :
    spinOrbitAction x D =
      sigmaX (-Complex.I • (x 1 • D 2 - x 2 • D 1)) +
      sigmaY (-Complex.I • (x 2 • D 0 - x 0 • D 2)) + sigmaZ (orbitalZ x D) := by
  funext i
  fin_cases i <;> simp [spinOrbitAction,radialAction,slash,A,standardCoeffs,Fin.sum_univ_three,
    sigmaX,sigmaY,sigmaZ,orbitalZ,dotProduct,Fin.sum_univ_four,Complex.real_smul,
    Matrix.vecHead,Matrix.vecTail] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spinOrbit_stretched (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (p q : ℝ)
    (hx : 0 < ‖x‖) :
    let r := ‖x‖
    let u := pole flip
    spinOrbitAction x (stretchedJet l flip P Q x p q) =
      winding l x • ((((l : ℝ) * largeWave P r) • u) +
        Complex.I • ((-((l : ℝ) + 2) * lowerWave Q r) • slash x u)) := by
  dsimp only
  rw [spinOrbitAction,stretched_radial l flip P Q p q hx,stretched_contract l flip P Q p q hx,
    ← smul_sub]
  congr 1
  rw [largeWave,lowerWave]
  simp only [smul_comm Complex.I (_ : ℝ)]
  generalize Complex.I • slash x (pole flip) = z
  match_scalars <;> field_simp <;> ring

theorem k_stretched (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (p q : ℝ)
    (hx : 0 < ‖x‖) :
    angularK x (stretched l flip P Q x) (stretchedJet l flip P Q x p q) =
      -signedMass flip (l + 1) • stretched l flip P Q x := by
  rw [angularK, spinOrbit_stretched l flip P Q p q hx, stretched, spinor,
    ← smul_add, Matrix.mulVec_smul,smul_comm (-signedMass flip (l + 1)) (winding l x),
    ← smul_neg]
  congr 1
  have a := pole_upper flip 1
  have b := pole_lower flip 1 x
  rw [one_smul] at a b
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,a,b,smul_add,smul_comm Complex.I (_ : ℝ)]
  generalize Complex.I • slash x (pole flip) = z
  cases flip <;> simp only [signedMass,Bool.false_eq_true,ite_false,ite_true] <;>
    match_scalars <;> ring

end Zitter.BoundElectron
