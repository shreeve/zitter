/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalExchange

/-!
# From the three Minkowski poles to one Euclidean denominator

The change of energy contour is at fixed real three-momentum. The real
part of the shift is a translation. The factor -i is the product of the
contour differential and three minus signs in the denominator.
-/

noncomputable section
namespace Zitter.Causal
open Complex MeasureTheory Vertex

variable {n : ℕ} {m ε w : ℝ} {p k : Spacetime}

def euclidDen (d ε : ℝ) (l : FourSpace) : ℂ := (‖l‖^2+d : ℝ) - ε*I

def wickNum (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) (u : Param) (l : FourSpace) :=
  2 * (u.2 : ℂ) * project G m p k (wickTriangle G m p k (translation p k u) l)

def rotated (G : Fin 4 → SpinMatrix n) (m w ε : ℝ) (p k : Spacetime) (u : Param)
    (l : FourSpace) :=
  wickNum G m p k u l / euclidDen (delta m (Q (k-p)) w u) ε l ^ 3

private theorem rotated_denom (m w ε : ℝ) (p k : Spacetime) (u : Param) (q : Space) (y : ℝ) :
    (y*I)^2 - energySq m w p k q u + ε*I =
      -euclidDen (delta m (Q (k-p)) w u) ε (point y (q - space (translation p k u))) := by
  rw [mul_pow, I_sq, energySq, euclidDen, euclidean]
  push_cast
  ring

/-- Rotation of the actual matrix integrand with x = r v, y = r (1-v). -/
theorem rotated_line (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (ht : Q (k - p) < 0)
    (hw : 0 < w) (hε : 0 < ε) (q : Space) {u : Param} (hu : u ∈ square) :
    Integrable (fun y => rotated G m w ε p k u (point y (q - space (translation p k u)))) ∧
    (∫ x, weighted G m w ε p k q u x) =
      -I * ∫ y, rotated G m w ε p k u (point y (q - space (translation p k u))) := by
  let c := translation p k u
  let s := q - space c
  let P := timePoly G m p k c s
  let B := energySq m w p k q u
  have hB : 0 < B := add_pos_of_nonneg_of_pos (magnitude_nonneg _) (delta_pos hm ht.le hw hu)
  have r := wick_energy hε hB P (time_quadratic G m p k c s)
  have e (x : ℝ) : weighted G m w ε p k q u (x + c 0) =
      2 * (u.2 : ℂ) * (P x / ((x : ℂ)^2 - B + ε*I)^3) := by
    have t : c + four x s = four (x + c 0) q := by
      rw [← eq_sub_iff_add_eq', four_sub, add_sub_cancel_right]
    rw [weighted, numerator, energy_denom, mul_div_assoc]
    dsimp only [P, B, c]
    rw [real_time, t, add_sub_cancel_right]
  have d (y : ℝ) : P (y*I) / ((y*I)^2 - B + ε*I)^3 =
      -(project G m p k (wickTriangle G m p k c (point y s)) /
        euclidDen (delta m (Q (k-p)) w u) ε (point y s)^3) := by
    rw [show P = timePoly G m p k c s from rfl, imaginary_time, show B = energySq m w p k q u
      from rfl, rotated_denom, Odd.neg_pow (by decide : Odd 3), div_neg]
  constructor
  · have z := ((vertical_int (ε := ε) hB P (time_quadratic G m p k c s)).neg.const_mul
      (2 * (u.2 : ℂ)))
    apply z.congr
    exact Filter.Eventually.of_forall fun y => by
      simp only [Pi.neg_apply, d, neg_neg, rotated, wickNum, mul_div_assoc]
      rfl
  rw [← integral_add_right_eq_self (weighted G m w ε p k q u) (c 0)]
  simp only [e, integral_const_mul, r, d, integral_neg, rotated, wickNum, mul_div_assoc]
  dsimp only [c, s]
  ring

end Zitter.Causal
