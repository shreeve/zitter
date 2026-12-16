/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitSpin

/-!
# Positive-energy external states in the Breit frame

Construct the two columns from rest spin labels, check the free
equation and both normalizations, and obtain the external spin sum.
The upper block used to read the current then has the precise
normalization of a transition between these states.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Matrix Complex

private def rest : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0; 0, 0]

private def scale (m b : ℝ) := (Real.sqrt (energy m b + m))⁻¹

/-- The columns carry the two rest spin labels along z. -/
def states (m b : ℝ) :=
  scale m b • (fermion γhatUp m (breit m b) * rest)

/-- Row spinors with the Dirac adjoint. -/
def adjoint (m b : ℝ) := (states m b)ᴴ * γhatUp 0

/-- All four amplitudes between normalized external states. -/
def transition (m b : ℝ) (X : SpinMatrix 4) :=
  adjoint m b * X * states m (-b)

variable {m : ℝ}
local notation "F" b:max => fermion γhatUp m (breit m b)

private lemma scale_sq (hm : 0 < m) (b : ℝ) :
    scale m b * scale m b = (energy m b + m)⁻¹ := by
  rw [scale, ← mul_inv, ← sq, Real.sq_sqrt (add_pos (energy_pos hm b) hm).le]

private lemma scale_neg (m b : ℝ) : scale m (-b) = scale m b := by simp [scale, energy]

private lemma rest_project :
    rest * restᴴ = (1/2 : ℝ) • ((1 : SpinMatrix 4) + γhatUp 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rest, γhatUp, η, γhat, Matrix.mul_apply, Fin.sum_univ_two, real_smul,
      Matrix.one_apply]

private lemma upper_block (X : SpinMatrix 4) :
    restᴴ * X * rest = !![X 0 0, X 0 1; X 1 0, X 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rest, Matrix.mul_apply, Fin.sum_univ_four]

private lemma rest_fermion (b : ℝ) :
    restᴴ * F b * rest = (energy m b + m) • (1 : SpinMatrix 2) := by
  rw [upper_block]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fermion, slash, breit, γhatUp, γhat, η,
    Fin.sum_univ_four, energy, real_smul]

private lemma adjoint_eq (b : ℝ) :
    adjoint m b = scale m b • (restᴴ * F b) := by
  rw [adjoint, states, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    conjTranspose_mul, Matrix.mul_assoc]
  apply congrArg (fun A : Matrix (Fin 2) (Fin 4) ℂ => scale m b • A)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rest, fermion, slash, breit, γhatUp, γhat, η, Matrix.mul_apply,
      Fin.sum_univ_four, real_smul]

private lemma left (hm : 0 < m) (b : ℝ) :
    slash γhatUp (breit m b) * F b = m • F b := by
  simpa only [gammaOf_standard] using
    slash_fermion (standard_relativistic m) hm.ne' (breit_shell m b)

theorem states_dirac (hm : 0 < m) (b : ℝ) :
    slash γhatUp (breit m b) * states m b = m • states m b := by
  rw [states, Matrix.mul_smul, ← Matrix.mul_assoc, left hm, Matrix.smul_mul,
    smul_comm (scale m b)]

private lemma square (hm : 0 < m) (b : ℝ) :
    F b * F b = (2*m) • F b := by
  conv_lhs => lhs; rw [fermion]
  rw [add_mul, left hm, smul_mul_assoc, one_mul]
  module

private lemma time_component (hm : 0 < m) (b : ℝ) :
    F b * γhatUp 0 * F b = (2*energy m b) • F b := by
  have e := slash_gamma (standard_relativistic m) hm.ne' (breit m b) 0
  rw [gammaOf_standard, show breit m b 0 = energy m b from rfl] at e
  conv_lhs => lhs; lhs; rw [fermion]
  rw [add_mul, eq_sub_of_add_eq e, smul_mul_assoc, one_mul, add_mul, sub_mul, smul_mul_assoc,
    one_mul, mul_assoc, left hm, mul_smul_comm, smul_mul_assoc, sub_add_cancel]

theorem states_mass (hm : 0 < m) (b : ℝ) :
    adjoint m b * states m b = (2*m) • (1 : SpinMatrix 2) := by
  rw [adjoint_eq, states, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_sq hm,
    Matrix.mul_assoc, ← Matrix.mul_assoc (F b), square hm, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, rest_fermion, smul_comm (2*m),
    inv_smul_smul₀ (add_pos (energy_pos hm b) hm).ne']

theorem states_energy (hm : 0 < m) (b : ℝ) :
    (states m b)ᴴ * states m b = (2*energy m b) • (1 : SpinMatrix 2) := by
  have e : (states m b)ᴴ = adjoint m b * γhatUp 0 := by
    have t : γhatUp 0 * γhatUp 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four]
    rw [adjoint, Matrix.mul_assoc, t, Matrix.mul_one]
  rw [e, adjoint_eq, states, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    scale_sq hm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (γhatUp 0),
    ← Matrix.mul_assoc (F b), ← mul_assoc, time_component hm, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, rest_fermion, smul_comm (2*energy m b),
    inv_smul_smul₀ (add_pos (energy_pos hm b) hm).ne']

theorem states_sum (hm : 0 < m) (b : ℝ) :
    states m b * adjoint m b = F b := by
  rw [adjoint_eq, states, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_sq hm,
    Matrix.mul_assoc, ← Matrix.mul_assoc rest, rest_project, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.one_mul, mul_add, ← mul_assoc, time_component hm, square hm]
  rw [show (1/2 : ℝ) • ((2*m) • F b + (2*energy m b) • F b) =
    (energy m b + m) • F b by module, inv_smul_smul₀ (add_pos (energy_pos hm b) hm).ne']

/-- The upper 2 × 2 block is exactly (E+m) times the transition
matrix for any input, including a complex, unintegrated numerator. -/
theorem transition_eq (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    let Y := current m b X
    (energy m b + m) • transition m b X = !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] := by
  dsimp only
  rw [transition, adjoint_eq, states, scale_neg, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul (scale m b), scale_sq hm,
    smul_inv_smul₀ (add_pos (energy_pos hm b) hm).ne', ← upper_block]
  simp only [current, shell, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]

end Zitter.Breit
