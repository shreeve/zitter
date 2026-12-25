/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCartesian

/-!
# The spin current and the moment of the two-state space
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField

/-- The angular doublet with the two radial amplitudes left free. -/
def column (x : Position) (u : Column) (f h : ℝ) : Column :=
  f • u + Complex.I • (h • slash x u)

theorem column_up (x : Position) (f h : ℝ) :
    column x spinUp f h =
      ![↑f, 0, -Complex.I * ↑h * ↑(x 2),
        ↑h * ↑(x 1) - Complex.I * ↑h * ↑(x 0)] := by
  funext i
  fin_cases i <;>
    simp [column, slash, spinUp, A, standardCoeffs, Matrix.vecHead,
      Fin.sum_univ_three, Complex.real_smul, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im]

theorem column_down (x : Position) (f h : ℝ) :
    column x spinDn f h =
      ![0, ↑f, -↑h * ↑(x 1) - Complex.I * ↑h * ↑(x 0),
        Complex.I * ↑h * ↑(x 2)] := by
  funext i
  fin_cases i <;>
    simp [column, slash, spinDn, A, standardCoeffs, Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_three, Complex.real_smul, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im]

theorem current_up (x : Position) (f h : ℝ) :
    waveCurrent (column x spinUp f h) =
      ![f ^ 2 + h ^ 2 * ‖x‖ ^ 2, -2 * f * h * x 1, 2 * f * h * x 0, 0] := by
  funext i
  fin_cases i <;>
    simp [column_up, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      EuclideanSpace.real_norm_sq_eq] <;> ring

theorem current_down (x : Position) (f h : ℝ) :
    waveCurrent (column x spinDn f h) =
      ![f ^ 2 + h ^ 2 * ‖x‖ ^ 2, 2 * f * h * x 1, -2 * f * h * x 0, 0] := by
  funext i
  fin_cases i <;>
    simp [column_down, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      EuclideanSpace.real_norm_sq_eq] <;> ring

theorem orthogonal (x : Position) (f h : ℝ) :
    star (column x spinUp f h) ⬝ᵥ column x spinDn f h = 0 := by
  simp [column_up, column_down, dotProduct, Fin.sum_univ_four]
  ring

/-- The off-diagonal Zeeman entry is odd under a half turn about the spin axis. -/
theorem spin_cross (x : Position) (f h : ℝ) :
    star (column x spinUp f h) ⬝ᵥ momentZ x (column x spinDn f h) =
      ↑(2 * f * h * x 2) * (-↑(x 0) + Complex.I * ↑(x 1)) := by
  apply Complex.ext <;>
    simp [column_up, column_down, momentZ, A, standardCoeffs, dotProduct,
      Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem spin_cross_rev (x : Position) (f h : ℝ) :
    star (column x spinDn f h) ⬝ᵥ momentZ x (column x spinUp f h) =
      ↑(2 * f * h * x 2) * (-↑(x 0) - Complex.I * ↑(x 1)) := by
  apply Complex.ext <;>
    simp [column_up, column_down, momentZ, A, standardCoeffs, dotProduct,
      Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem moment_up (x : Position) (f h : ℝ) :
    (star (column x spinUp f h) ⬝ᵥ momentZ x (column x spinUp f h)).re =
      (x 0 * x 0 + x 1 * x 1) * (2 * f * h) := by
  rw [moment_current, crossZ, current3, current_up]
  simp
  ring

theorem moment_down (x : Position) (f h : ℝ) :
    (star (column x spinDn f h) ⬝ᵥ momentZ x (column x spinDn f h)).re =
      -((x 0 * x 0 + x 1 * x 1) * (2 * f * h)) := by
  rw [moment_current, crossZ, current3, current_down]
  simp
  ring

end Zitter.BoundElectron
