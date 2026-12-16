/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitStates

/-!
# An explicit current measurement for every vertex

The magnetic reading is the mean of two transverse spin differences.
The electric reading averages the two charge amplitudes. No Dirac or
Pauli decomposition of the input matrices is assumed.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Causal Complex

abbrev Matrices := Fin 4 → SpinMatrix 4

/-- Average charge with the free charge normalization. -/
def electric (m b : ℝ) (X : Matrices) :=
  Matrix.trace (transition m b (X 0)) / (4 * m)

/-- The diagonal amplitude on the y spin state (1, ±i)/√2, for s = ±1. -/
def ySpin (s : ℝ) (Y : SpinMatrix 2) :=
  (Y 0 0 + (s*I)*Y 0 1 - (s*I)*(Y 1 0 + (s*I)*Y 1 1))/2

theorem y_difference (Y : SpinMatrix 2) :
    I * (ySpin 1 Y - ySpin (-1) Y) = Y 1 0 - Y 0 1 := by
  simp only [ySpin, ofReal_one, ofReal_neg]
  linear_combination -(Y 1 0 - Y 0 1) * I_sq

/-- Magnetic response from spin along z, with current in y. -/
def spinZ (m b : ℝ) (X : Matrices) :=
  let Y := transition m b (X 2)
  (-I) * (Y 0 0 - Y 1 1) / (4 * b)

/-- Magnetic response from spin along y, with current in z. -/
def spinY (m b : ℝ) (X : Matrices) :=
  let Z := transition m b (X 3)
  I * (ySpin 1 Z - ySpin (-1) Z) / (4 * b)

/-- Mean of the two transverse responses. -/
def transverse (m b : ℝ) (X : Matrices) := (spinZ m b X + spinY m b X)/2

/-- The combination of the two direct readings isolating the anomaly. -/
def excess (m b : ℝ) (X : Matrices) :=
  (m : ℂ)^2 / (energy m b : ℂ)^2 * (transverse m b X - electric m b X)

variable {m b : ℝ}

private theorem entries (hm : 0 < m) (b : ℝ) (X : SpinMatrix 4) :
    let Y := current m b X
    transition m b X = (h m b)⁻¹ • !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] := by
  dsimp only
  rw [← transition_eq hm]
  have eq (a : ℝ) (U : SpinMatrix 2) : a • U = (a:ℂ) • U := by
    ext
    simp [real_smul]
  rw [eq, ofReal_add, ← h, inv_smul_smul₀ (h_ne hm _)]

private theorem electric_eq (hm : 0 < m) (b : ℝ) (X : Matrices) :
    electric m b X = diag (current m b (X 0)) / (4 * m * h m b) := by
  rw [electric, entries hm]
  simp [Matrix.trace, Fin.sum_univ_two, diag, div_eq_mul_inv]
  ring

theorem spinZ_eq (hm : 0 < m) (b : ℝ) (X : Matrices) :
    spinZ m b X = alongZ (current m b (X 2)) / (4 * b * h m b) := by
  simp [spinZ, entries hm, alongZ, div_eq_mul_inv]
  ring

theorem spinY_eq (hm : 0 < m) (b : ℝ) (X : Matrices) :
    spinY m b X = alongY (current m b (X 3)) / (4 * b * h m b) := by
  simp [spinY, y_difference, entries hm, alongY, div_eq_mul_inv]
  ring

private theorem transverse_eq (hm : 0 < m) (b : ℝ) (X : Matrices) :
    transverse m b X =
      (alongZ (current m b (X 2)) + alongY (current m b (X 3))) / (8 * b * h m b) := by
  rw [transverse, spinZ_eq hm, spinY_eq hm]
  ring

private def first (m b : ℝ) (X : Matrices) :=
  Matrix.trace (∑ i, η i • (γhatUp i * current m b (X i)))

private def second (m b : ℝ) (X : Matrices) :=
  Matrix.trace (∑ i, (η i * (breit m (-b) i + breit m b i)) • current m b (X i))

private def combine (m b : ℝ) (X : Matrices) :=
  let t := Q (breit m b - breit m (-b))
  let s := 4*m^2-t
  ((-4*m)/(4*t*s^2)) • ((2*m^2+t) • second m b X - (m*s) • first m b X)

private theorem combine_re (m b : ℝ) (X : Matrices) :
    (combine m b X).re = readShell γhatUp m (breit m (-b)) (breit m b) X := by
  change _ = pauliRead γhatUp m (breit m (-b)) (breit m b)
    (fun i => current m b (X i))
  have st (Y : SpinMatrix 4) : spinTrace Y = Y.trace.re := rfl
  simp only [combine, smul_re, sub_re, smul_eq_mul, first, second, pauliRead, st]
  norm_num
  ring

private theorem current_smul (m b : ℝ) (a : ℂ) (X : SpinMatrix 4) :
    current m b (a • X) = a • current m b X := by
  simp only [current, shell, LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm, smul_mul_assoc]

private theorem combine_phase (m b : ℝ) (X : Matrices) :
    combine m b (I • X) = I * combine m b X := by
  have e (x : ℝ) (Y : SpinMatrix 4) : x • (I • Y) = I • (x • Y) := smul_comm _ _ _
  simp only [combine, first, second, Pi.smul_apply, current_smul, mul_smul_comm, e,
    ← Finset.smul_sum, Matrix.trace_smul, smul_eq_mul, real_smul]
  ring

private theorem trace_formula (m b : ℝ) (X : Matrices) :
    project γhatUp m (breit m (-b)) (breit m b) X = combine m b X := by
  apply Complex.ext
  · rw [project_real, combine_re]
  have r := combine_re m b (I • X)
  rw [combine_phase, ← project_real, map_smul, smul_eq_mul, I_mul_re, I_mul_re] at r
  exact (neg_inj.mp r).symm

private theorem charge_trace (hm : 0 < m) (b : ℝ) (X : Matrices) :
    second m b X = 16 * m * (energy m b : ℂ)^2 * electric m b X := by
  rw [second, Matrix.trace_sum]
  simp only [Matrix.trace_smul, Fin.sum_univ_four, total_trace hm, real_smul]
  simp [η, breit, electric_eq hm, energy]
  have u := h_ne hm b
  have v : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  field_simp
  ring

private theorem spin_trace (hm : 0 < m) (hb : 0 < b) (X : Matrices) :
    first m b X = 8 * (m : ℂ)^2 * electric m b X -
      16 * (b : ℂ)^2 * transverse m b X := by
  rw [first, Matrix.trace_sum]
  simp only [Matrix.trace_smul, Fin.sum_univ_four, real_smul,
    temporal_trace hm, parallel_trace hm, transverse_y hm, transverse_z hm]
  simp [η, electric_eq hm, transverse_eq hm, ratio]
  have u := h_ne hm b
  have v : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have w : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  field_simp
  ring

/-- The trace projector equals a combination of explicit spin and
charge readings for any four complex input matrices. -/
theorem read_currents (hm : 0 < m) (hb : 0 < b) (X : Matrices) :
    project γhatUp m (breit m (-b)) (breit m b) X = excess m b X := by
  rw [trace_formula]
  simp only [combine, breit_transfer, charge_trace hm, spin_trace hm hb, real_smul, excess]
  push_cast
  have r := energy_square m b
  have ht : (energy m b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy_pos hm b).ne'
  have w : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  rw [show 4*(m:ℂ)^2 - -4*(b:ℂ)^2 = 4*(energy m b : ℂ)^2 by rw [r]; ring]
  field_simp
  ring

/-- The same transverse scale is obtained using either polarization. -/
theorem transverse_free (m b : ℝ) :
    alongZ (current m b (γhatUp 2)) = 4 * b * h m b ∧
    alongY (current m b (γhatUp 3)) = 4 * b * h m b := by
  simp [alongZ, alongY, current, shell, fermion, slash, breit, γhatUp, γhat, η,
    Matrix.mul_apply, Fin.sum_univ_four, real_smul, h, energy]
  constructor
  · ring_nf
    simp [I_sq]
  · ring

local notation "B" => magnetic γhatUp m (breit m b - breit m (-b))

private theorem same (hm : 0 < m) (i : Fin 4)
    (e : breit m (-b) i + breit m b i = 0) (F H : ℂ) :
    current m b ((F • γhatUp + H • B) i) = (F+H) • current m b (γhatUp i) := by
  have g := magnetic_gordon (standard_relativistic m) hm.ne'
    (breit_shell m (-b)) (breit_shell m b) i
  rw [gammaOf_standard, e, zero_div, zero_smul, sub_zero] at g
  change current m b (B i) = current m b (γhatUp i) at g
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, current_smul, current_smul, g, add_smul]

/-- With arbitrary complex form factors, the two transverse spin
differences give the same sum. -/
theorem channels_basis (hm : 0 < m) (hb : 0 < b) (F H : ℂ) :
    spinZ m b (F • γhatUp + H • B) = F+H ∧ spinY m b (F • γhatUp + H • B) = F+H := by
  have y := same (b := b) hm 2 (by simp [breit]) F H
  have z := same (b := b) hm 3 (by simp [breit]) F H
  have az (c : ℂ) (Y : SpinMatrix 4) : alongZ (c • Y) = c * alongZ Y := by
    simp [alongZ]
    ring
  have ay (c : ℂ) (Y : SpinMatrix 4) : alongY (c • Y) = c * alongY Y := by
    simp [alongY, mul_sub]
  rw [spinZ_eq hm, spinY_eq hm, y, z, az, ay, (transverse_free m b).1, (transverse_free m b).2]
  have w : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have u := h_ne hm b
  constructor <;> field_simp

theorem transverse_basis (hm : 0 < m) (hb : 0 < b) (F H : ℂ) :
    transverse m b (F • γhatUp + H • B) = F+H := by
  rw [transverse, (channels_basis hm hb F H).1, (channels_basis hm hb F H).2]
  ring

/-- A charge by itself gives zero. Adding one unit of magnetic
coupling gives one, even in the presence of complex charge terms. -/
theorem excess_basis (hm : 0 < m) (hb : 0 < b) (F H : ℂ) :
    excess m b (F • γhatUp + H • B) = H := by
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  rw [← read_currents hm hb, ← gammaOf_standard]
  exact Dressed.complex_read (standard_relativistic m) hm.ne'
    (breit_shell _ _) (breit_shell _ _) (by decide) ht F H

theorem electric_basis (hm : 0 < m) (hb : 0 < b) (F H : ℂ) :
    electric m b (F • γhatUp + H • B) = F - (b:ℂ)^2/(m:ℂ)^2 * H := by
  have e := excess_basis hm hb F H
  rw [excess, transverse_basis hm hb] at e
  have v : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have u : (energy m b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy_pos hm b).ne'
  field_simp at e ⊢
  rw [energy_square] at e
  linear_combination -e

end Zitter.Breit
