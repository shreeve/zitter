/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularEigen

/-!
# The two angular derivatives of the winding factor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem winding_axial (l : ℕ) (x : Position) :
    -Complex.I * ((x 0 : ℂ) * windingJet l x 1 - (x 1 : ℂ) * windingJet l x 0) =
      (l : ℂ) * winding l x := by
  have h := winding_product l x
  rw [azimuth] at h
  simp only [windingJet, azimuth, axis_coord, ite_eq_left, Fin.isValue, one_ne_zero, zero_ne_one,
    ite_false, Complex.ofReal_zero, Complex.ofReal_one]
  linear_combination (norm := (ring_nf; simp [Complex.I_sq])) h

theorem winding_radial (l : ℕ) (hx : 0 < ‖x‖) :
    ∑ i : Fin 3, (x i : ℂ) * windingJet l x i = 0 := by
  have n : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := winding_product l x
  have j : (‖x‖ : ℂ) ^ 2 =
      (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 := by
    exact_mod_cast (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] :
      ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  rw [azimuth] at h
  simp only [Fin.sum_univ_three, windingJet, azimuth, axis_coord, ite_eq_left, Fin.isValue,
    one_ne_zero, zero_ne_one, ite_false, Complex.ofReal_zero, Complex.ofReal_one,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  linear_combination (norm := (field_simp; ring)) h + (l : ℂ) * winding l x / (‖x‖ : ℂ) ^ 2 * j

/-- Contraction with the position vector. -/
def radialAction (x : Position) (D : Fin 3 → Column) := ∑ i, x i • D i

theorem radial_gradient (hx : 0 < ‖x‖) (u : Column) (f h w : ℝ) :
    radialAction x (gradient x u f h w) =
      (‖x‖ * f) • u + Complex.I • ((‖x‖ * h + w) • slash x u) := by
  have j (t : ℝ) : ∑ i : Fin 3, x i * (t * (x i / ‖x‖)) = ‖x‖ * t := by
    have y : ∑ i : Fin 3, x i ^ 2 = ‖x‖ ^ 2 := EuclideanSpace.real_norm_sq_eq x |>.symm
    simp_rw [show ∀ i, x i * (t * (x i / ‖x‖)) = x i ^ 2 * (t / ‖x‖) from
      fun i => by ring, ← Finset.sum_mul, y]
    field_simp
  simp only [radialAction,gradient,smul_add,smul_comm (_ : ℝ) Complex.I,
    smul_comm (x _) w,← mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,
    ← Finset.sum_smul,j,add_smul,slash]
  simp only [mul_smul,Finset.smul_sum]

end Zitter.BoundElectron
