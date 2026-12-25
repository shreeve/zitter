/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularK

/-!
# The projection and raising generators of total angular momentum
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

/-- Twice the total angular momentum projection, in units of hbar. -/
def twiceJz (x : Position) (u : Column) (D : Fin 3 → Column) :=
  (2 : ℂ) • orbitalZ x D + sigmaZ u

/-- Total angular momentum raising operator Jx + i Jy. -/
def jRaise (x : Position) (u : Column) (D : Fin 3 → Column) : Column :=
  x 2 • (D 0 + Complex.I • D 1) - azimuth x • D 2 + ![u 1,0,u 3,0]

theorem raise_action (x : Position) (u : Column) (D : Fin 3 → Column) :
    jRaise x u D = (-Complex.I) • (x 1 • D 2 - x 2 • D 1) +
      Complex.I • ((-Complex.I) • (x 2 • D 0 - x 0 • D 2)) +
      (1/2 : ℂ) • (sigmaX u + Complex.I • sigmaY u) := by
  funext i
  fin_cases i <;> simp [jRaise,azimuth,sigmaX,sigmaY,Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem raise_winding (l : ℕ) (x : Position) :
    (x 2 : ℂ) * (windingJet l x 0 + Complex.I * windingJet l x 1) -
      azimuth x * windingJet l x 2 = 0 := by
  simp only [windingJet, azimuth, axis_coord, ite_eq_left, Fin.isValue,
    one_ne_zero, zero_ne_one, ite_false, Complex.ofReal_zero, Complex.ofReal_one,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  ring_nf
  simp [Complex.I_sq]

theorem base_projection (x : Position) (a b f h : ℝ) (flip : Bool) :
    let u := pole flip
    twiceJz x (column x u a b) (gradient x u f h b) = column x u a b := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [twiceJz,orbitalZ,sigmaZ,column,gradient,slash,pole,spinUp,
      A,standardCoeffs,Fin.sum_univ_three,Complex.real_smul,Matrix.vecHead,Matrix.vecTail]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem base_raise (x : Position) (a b f h : ℝ) (flip : Bool) :
    let u := pole flip
    jRaise x (column x u a b) (gradient x u f h b) = 0 := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [jRaise,azimuth,column,gradient,slash,pole,spinUp,
      A,standardCoeffs,Fin.sum_univ_three,Complex.real_smul,Matrix.vecHead,Matrix.vecTail]
    <;> ring_nf <;> simp

end Zitter.BoundElectron
