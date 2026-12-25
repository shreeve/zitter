/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelMinimum
import Zitter.BoundCartesian

/-!
# Angular waves in Cartesian coordinates
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

/-- The azimuthal polynomial of degree one. -/
def azimuth (x : Position) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

/-- The dimensionless angular factor in a stretched state. -/
def winding (l : ℕ) (x : Position) : ℂ := (azimuth x / (‖x‖ : ℂ)) ^ l

def windingJet (l : ℕ) (x : Position) (i : Fin 3) : ℂ :=
  (l : ℂ) * winding (l-1) x / ‖x‖ * azimuth (axis i) -
    (l : ℂ) * winding l x / (‖x‖ : ℂ) ^ 2 * (x i : ℂ)

theorem azimuth_deriv (x : Position) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => azimuth (x + t • axis i)) (azimuth (axis i)) 0 := by
  have a (j : Fin 3) : HasDerivAt (fun t : ℝ => (x + t • axis i) j) (axis i j) 0 := by
    have t := ((hasDerivAt_id' (0 : ℝ)).mul_const (axis i j)).const_add (x j)
    rw [one_mul] at t
    exact t
  exact (a 0).ofReal_comp.add ((a 1).ofReal_comp.mul_const Complex.I)

theorem winding_product (l : ℕ) (x : Position) :
    (l : ℂ) * winding (l-1) x / ‖x‖ * azimuth x = l * winding l x := by
  cases l with
  | zero => simp
  | succ l =>
    simp only [winding, Nat.succ_sub_one, pow_succ]
    ring

theorem winding_deriv (l : ℕ) (hx : 0 < ‖x‖) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => winding l (x + t • axis i)) (windingJet l x i) 0 := by
  have n : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have a := (azimuth_deriv x i).fun_div (radius_deriv hx i).ofReal_comp
    (by simpa using n)
  refine (a.pow l).congr_deriv ?_
  simp only [zero_smul, add_zero, windingJet, Complex.ofReal_div]
  have q := winding_product l x
  unfold winding at q ⊢
  field_simp at q ⊢
  linear_combination -(x i : ℂ) * q

theorem horizontal_norm (hr : 0 < r) : ‖r • axis 0‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h : ‖axis 0‖ = 1 := by
    have e : ‖axis 0‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq, axis_coord]
    nlinarith [norm_nonneg (axis 0)]
  rw [h, mul_one]

theorem winding_horizontal (l : ℕ) (hr : 0 < r) : winding l (r • axis 0) = 1 := by
  rw [winding, horizontal_norm hr]
  simp [azimuth, axis_coord, hr.ne']

theorem winding_axis (l : ℕ) (r : ℝ) : winding (l+1) (r • axis 2) = 0 := by
  simp [winding, azimuth, axis_coord]

end Zitter.BoundElectron
