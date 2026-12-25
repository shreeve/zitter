/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCircularAngle

/-!
# Transport of a radial Dirac phase by an angle difference
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Non-potential part of the angle derivative. The argument y is Q/P. -/
def spinTurn (k r y : ℝ) := (y ^ 2 - 1 + (k / r) * (2 * y)) / (1 + y ^ 2)

/-- Logarithmic derivative of the radial amplitude. -/
def spinLength (k r y : ℝ) := (k / r * (y ^ 2 - 1) - 2 * y) / (1 + y ^ 2)

/-- Tangent of a difference of angles, used only with 1 + x*y > 0. -/
def turnRatio (x y : ℝ) := (x - y) / (1 + x * y)

theorem turnRatio_zero (x : ℝ) : turnRatio x 0 = x := by simp [turnRatio]

theorem turnRatio_self (x : ℝ) : turnRatio x x = 0 := by simp [turnRatio]

theorem Channel.turn (h : Channel k 1 E V P Q) (hr : 0 < r) (hp : 0 < P r) :
    let y := Q r / P r
    HasDerivAt (fun x => Q x / P x)
      ((1 + y ^ 2) * (E - V r + spinTurn k r y)) r := by
  intro y
  refine ((h.lower r hr).fun_div (h.upper r hr) hp.ne').congr_deriv ?_
  unfold spinTurn
  rw [mul_add, mul_div_cancel₀ _ (by positivity : 1 + y ^ 2 ≠ 0)]
  unfold y
  field_simp
  ring

theorem turnRatio_slope (h : HasDerivAt P ((1 + (P r) ^ 2) * a) r)
    (j : HasDerivAt Q ((1 + (Q r) ^ 2) * b) r)
    (u : 0 < 1 + P r * Q r) :
    HasDerivAt (fun x => turnRatio (P x) (Q x))
      ((1 + turnRatio (P r) (Q r) ^ 2) * (a - b)) r := by
  refine ((h.fun_sub j).fun_div ((h.mul j).const_add 1) u.ne').congr_deriv ?_
  simp only [turnRatio, Pi.mul_apply]
  field_simp
  ring

theorem turnRatio_rotate (k r : ℝ) (h : 0 < 1 + x * y) :
    spinTurn k r (turnRatio x y) =
      ((1 - y ^ 2) * spinTurn k r x + 2 * y * spinLength k r x) / (1 + y ^ 2) := by
  have p : 1 + turnRatio x y ^ 2 =
      (1 + x ^ 2) * (1 + y ^ 2) / (1 + x * y) ^ 2 := by
    unfold turnRatio
    field_simp
    ring
  unfold spinTurn spinLength
  rw [p, turnRatio]
  field_simp
  ring

/-- The phase comparison is exact. The uncompensated term is controlled
by the difference of the reference logarithmic amplitude slopes. -/
theorem turnRatio_order (h : 0 < 1 + x * a) (j : 0 < 1 + y * a) (u : 0 ≤ a)
    (i : spinTurn n r x ≤ spinTurn k r y)
    (v : spinLength k r y < spinLength n r x) :
    let f := spinTurn n r x - spinTurn k r y
    let g := spinTurn n r (turnRatio x a) - spinTurn k r (turnRatio y a)
    f ≤ g ∧ (f = g → a = 0) := by
  intro f g
  have w : (g - f) * (1 + a ^ 2) =
      2 * a * ((spinLength n r x - spinLength k r y) +
        a * (spinTurn k r y - spinTurn n r x)) := by
    unfold f g
    rw [turnRatio_rotate n r h, turnRatio_rotate k r j]
    field_simp
    ring
  have p := add_pos_of_pos_of_nonneg (sub_pos.mpr v) (mul_nonneg u (sub_nonneg.mpr i))
  have q : 0 ≤ (g - f) * (1 + a ^ 2) :=
    (mul_nonneg (by positivity) p.le).trans w.ge
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left q (by positivity)), ?_⟩
  intro t
  rw [t, sub_self, zero_mul] at w
  exact (mul_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_right p.ne')).resolve_left two_ne_zero

end Zitter.BoundElectron
