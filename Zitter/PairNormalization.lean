/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingDegree

/-!
# Normalizing the two homogeneous forms

A nonzero value at any point suffices for strict positivity of
the total charge. Multiplying both polynomials by the same
nonzero constant preserves every nonzero lightlike value.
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

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

theorem hopfForm_scale (k : ℕ) (c : ℂ) (p : Polynomial ℂ) (x : Spacetime) :
    hopfForm k (C c * p) x = c * hopfForm k p x := by
  simp only [hopfForm, coeff_C_mul, Finset.mul_sum, mul_assoc]

theorem hopfPair_scaled_density (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ)
    (c : ℂ) (x : Spacetime) :
    waveCurrent (hopfPair k (C c * p) (C c * p') m x) 0 =
      ‖c‖^2 * waveCurrent (hopfPair k p p' m x) 0 := by
  simp only [hopfPair_density, hopfForm_scale, norm_mul, mul_pow]
  ring

theorem hopfPair_scaled_charge (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ)
    (c : ℂ) (t : ℝ) :
    chargeAt (hopfPair k (C c * p) (C c * p') m) t =
      ‖c‖^2 * chargeAt (hopfPair k p p' m) t := by
  rw [← profile_charge, ← profile_charge]
  simp only [profile,hopfPair_scaled_density,integral_const_mul]

theorem hopfPair_scaled_spot {c : ℂ} (h : c ≠ 0) :
    NullAt (hopfPair k (C c * p) (C c * p') m) x ↔ NullAt (hopfPair k p p' m) x := by
  have d := pow_pos (norm_pos_iff.mpr h) 2
  rw [NullAt, NullAt, hopfPair_scaled_density, mul_pos_iff_of_pos_left d]
  apply and_congr_right'
  simp only [hopfPair, lossWave_null_iff, hopfForm_scale, massTurn]
  rw [mul_assoc c, ← mul_neg c, mul_right_inj' h, mul_right_inj' h]

theorem hopfPair_charge_pos (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (pos : 0 < waveCurrent (hopfPair k p p' m x) 0) :
    0 < chargeAt (hopfPair k p p' m) (x 0) := by
  let f := fun y => waveCurrent (hopfPair k p p' m (slice (x 0) y)) 0
  have i : Integrable f := hopfPair_integrable hp hr _ _
  have c : Continuous f := (current_continuous 0).comp
    ((hopfPair_smooth hp hr m).continuous.comp (smooth_slice _).continuous)
  have n (y) : 0 ≤ f y := density_nonneg _
  rw [← profile_charge]
  apply lt_of_le_of_ne (integral_nonneg n)
  intro e
  have he := (integral_eq_zero_iff_of_nonneg n i).mp e.symm
  have b := congrFun (Measure.eq_of_ae_eq he c continuous_zero) (fun i => x i.succ)
  exact pos.ne' (by simpa only [f, slice_space, Pi.zero_apply] using b)

theorem hopfPair_normalize (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (pos : 0 < waveCurrent (hopfPair k p p' m x) 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ t, chargeAt (hopfPair k (C c * p) (C c * p') m) t = 1 := by
  let a := chargeAt (hopfPair k p p' m) (x 0)
  have b : 0 < a := hopfPair_charge_pos hp hr pos
  refine ⟨↑((√a)⁻¹ : ℝ), by exact Complex.ofReal_ne_zero.mpr (by positivity), fun t => ?_⟩
  have e := hopf_charge_static (hopfPair_dirac one_ne_zero hp hr m)
    (hopfPair_smooth hp hr m) (hopfPair_zero one_ne_zero hp hr m) t (x 0)
  rw [hopfPair_scaled_charge,e,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt b.le]
  exact inv_mul_cancel₀ b.ne'

end Zitter.SelfField
