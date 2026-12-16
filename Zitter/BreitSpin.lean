/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedWard

/-!
# Spin-resolved Breit currents at finite transfer

In the standard representation the upper two rows and columns select
the two rest-spin labels. The remaining entries of an arbitrary
on-shell vertex matrix are fixed by its upper 2 × 2 block.
-/

noncomputable section
namespace Zitter.Breit
open Complex Vertex

def energy (m b : ℝ) := Real.sqrt (m^2+b^2)

def h (m b : ℝ) : ℂ := (energy m b : ℂ) + m

def ratio (m b : ℝ) : ℂ := b / h m b

/-- The upper 2 × 2 block of this matrix contains the unnormalized
Breit spin amplitudes of X at external spatial momenta ±b along x. -/
def current (m b : ℝ) := shell γhatUp m (breit m (-b)) (breit m b)

variable {m b : ℝ}

theorem energy_pos (hm : 0 < m) (b : ℝ) : 0 < energy m b := by
  unfold energy
  positivity

theorem energy_square (m b : ℝ) : (energy m b : ℂ)^2 = (m:ℂ)^2 + (b:ℂ)^2 := by
  exact_mod_cast Real.sq_sqrt (show 0 ≤ m^2+b^2 by positivity)

theorem h_ne (hm : 0 < m) (b : ℝ) : h m b ≠ 0 := by
  rw [h, ← ofReal_add]
  exact ofReal_ne_zero.mpr (add_pos (energy_pos hm b) hm).ne'

private theorem legs (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    slash γhatUp (breit m b) * current m b X = m • current m b X ∧
      current m b X * slash γhatUp (breit m (-b)) = m • current m b X := by
  have l := slash_fermion (standard_relativistic m) hm.ne' (breit_shell m b)
  have r := fermion_slash (standard_relativistic m) hm.ne' (breit_shell m (-b))
  rw [gammaOf_standard] at l r
  simp only [current, shell, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rw [← mul_assoc, ← mul_assoc, l, smul_mul_assoc, smul_mul_assoc]
  rw [mul_assoc, r, mul_smul_comm]

private theorem row2 (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) (j : Fin 4) :
    current m b X 2 j = -ratio m b * current m b X 1 j := by
  have e := congrArg (fun A : SpinMatrix 4 => A 2 j) (legs hm b X).1
  simp [slash, breit, γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four, real_smul] at e
  rw [ratio, ← neg_div, div_mul_eq_mul_div, eq_div_iff (h_ne hm _)]
  unfold h energy
  linear_combination -e

private theorem row3 (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) (j : Fin 4) :
    current m b X 3 j = -ratio m b * current m b X 0 j := by
  have e := congrArg (fun A : SpinMatrix 4 => A 3 j) (legs hm b X).1
  simp [slash, breit, γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four, real_smul] at e
  rw [ratio, ← neg_div, div_mul_eq_mul_div, eq_div_iff (h_ne hm _)]
  unfold h energy
  linear_combination -e

private theorem col2 (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) (j : Fin 4) :
    current m b X j 2 = -ratio m b * current m b X j 1 := by
  have e := congrArg (fun A : SpinMatrix 4 => A j 2) (legs hm b X).2
  simp [slash, breit, γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four, real_smul] at e
  rw [ratio, ← neg_div, div_mul_eq_mul_div, eq_div_iff (h_ne hm _)]
  unfold h energy
  linear_combination -e

private theorem col3 (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) (j : Fin 4) :
    current m b X j 3 = -ratio m b * current m b X j 0 := by
  have e := congrArg (fun A : SpinMatrix 4 => A j 3) (legs hm b X).2
  simp [slash, breit, γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four, real_smul] at e
  rw [ratio, ← neg_div, div_mul_eq_mul_div, eq_div_iff (h_ne hm _)]
  unfold h energy
  linear_combination -e

/-- Spin sum for the electric amplitude. -/
def diag (Y : SpinMatrix 4) := Y 0 0 + Y 1 1

/-- Spin difference along z, with the phase for a current in y. -/
def alongZ (Y : SpinMatrix 4) := -I * (Y 0 0 - Y 1 1)

/-- Spin difference along y, with the phase for a current in z. -/
def alongY (Y : SpinMatrix 4) := Y 1 0 - Y 0 1

private lemma add_ratio (hm : 0 < m) (b : ℝ) :
    1 + ratio m b ^ 2 = 2 * energy m b / h m b := by
  have j := h_ne hm b
  unfold ratio
  field_simp
  unfold h
  linear_combination -(energy_square m b)

private lemma sub_ratio (hm : 0 < m) (b : ℝ) :
    1 - ratio m b ^ 2 = 2 * m / h m b := by
  have j := h_ne hm b
  unfold ratio
  field_simp
  unfold h
  linear_combination energy_square m b

theorem total_trace (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    Matrix.trace (current m b X) =
      (2 * energy m b / h m b) * diag (current m b X) := by
  rw [← add_ratio hm b]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
    row2 hm, row3 hm, col2 hm, col3 hm, diag]
  ring

theorem temporal_trace (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    Matrix.trace (γhatUp 0 * current m b X) =
      (2 * m / h m b) * diag (current m b X) := by
  rw [← sub_ratio hm b]
  simp [Matrix.trace, Fin.sum_univ_four, γhatUp, γhat, η, Matrix.vecMul, dotProduct,
    row2 hm, row3 hm, col2 hm, col3 hm, diag]
  ring

theorem parallel_trace (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    Matrix.trace (γhatUp 1 * current m b X) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, γhatUp, γhat, η, Matrix.vecMul, dotProduct,
    row2 hm, row3 hm, col2 hm, col3 hm]

theorem transverse_y (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    Matrix.trace (γhatUp 2 * current m b X) =
      2 * ratio m b * alongZ (current m b X) := by
  simp [Matrix.trace, Fin.sum_univ_four, γhatUp, γhat, η, Matrix.vecMul, dotProduct,
    row2 hm, row3 hm, col2 hm, col3 hm, alongZ]
  ring

theorem transverse_z (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    Matrix.trace (γhatUp 3 * current m b X) =
      2 * ratio m b * alongY (current m b X) := by
  simp [Matrix.trace, Fin.sum_univ_four, γhatUp, γhat, η, Matrix.vecMul, dotProduct,
    row2 hm, row3 hm, col2 hm, col3 hm, alongY]
  ring

end Zitter.Breit
