/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundWinding

/-!
# Two constant axial spin columns and the angular product rule
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

/-- The unflipped wave uses the first upper component. Flipping places
the spin column in the lower block and interchanges the radial roles. -/
def pole (flip : Bool) : Column := if flip then ![0, 0, 1, 0] else spinUp

def signedMass (flip : Bool) (m : ℝ) := if flip then -m else m

def raiseX (u : Column) := (A 0).mulVec u + Complex.I • (A 1).mulVec u

theorem pole_upper (flip : Bool) (m : ℝ) :
    m • CorrelationCircle.B.mulVec (pole flip) = signedMass flip m • pole flip := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [pole, spinUp, signedMass, CorrelationCircle.B, standardCoeffs]

theorem pole_lower (flip : Bool) (m : ℝ) (x : Position) :
    m • CorrelationCircle.B.mulVec (slash x (pole flip)) =
      -signedMass flip m • slash x (pole flip) := by
  have t (i : Fin 3) : CorrelationCircle.B * A i = -(A i * CorrelationCircle.B) :=
    standard_relations.anti _ _ (Fin.succ_ne_zero i).symm
  have d (i : Fin 3) :
      m • CorrelationCircle.B.mulVec ((A i).mulVec (pole flip)) =
      -signedMass flip m • (A i).mulVec (pole flip) := by
    rw [Matrix.mulVec_mulVec,t,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,smul_neg,
      ← Matrix.mulVec_smul,pole_upper,Matrix.mulVec_smul,neg_smul]
  simp only [slash,Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [smul_comm m, d, smul_comm (-signedMass flip m)])

theorem raise_pole (flip : Bool) : raiseX (pole flip) = 0 := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [raiseX,pole,spinUp,A,standardCoeffs]

theorem raise_slash (x : Position) (flip : Bool) :
    raiseX (slash x (pole flip)) = (2 * azimuth x) • pole flip := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [raiseX,pole,spinUp,slash,A,standardCoeffs,dotProduct,
      Fin.sum_univ_four,Fin.sum_univ_three,azimuth,Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem winding_sum (x : Position) (l : ℕ) (u : Column) :
    (∑ i, (A i).mulVec (windingJet l x i • u)) =
      ((l : ℂ) * winding (l-1) x / ‖x‖) • raiseX u -
      ((l : ℂ) * winding l x / (‖x‖ : ℂ) ^ 2) • slash x u := by
  simp_rw [Matrix.mulVec_smul]
  simp only [windingJet,sub_smul,mul_smul,
    Finset.sum_sub_distrib,← Finset.smul_sum]
  simp [slash,Fin.sum_univ_three,raiseX,azimuth,axis_coord]

end Zitter.BoundElectron
