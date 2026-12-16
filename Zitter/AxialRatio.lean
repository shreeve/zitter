/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialIdentity

/-!
# Mass from a tested axial divergence and its conditioning

The two inputs are the axial current paired with the gradient
of a test and the pseudoscalar paired with the test itself. No
derivative of the measured data enters. A zero second input gives
no reading. The deterministic error estimate uses only measured
values and error bounds.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {s p m a b δ ε g : ℝ}

/-- Mass readout for a pair of signed weighted sums. -/
def axialRatio (s p : ℝ) : Option ℝ :=
  if p = 0 then none else some (-s / (2*p))

theorem axialRatio_examples :
    axialRatio 3 (-1) = some (3/2) ∧ axialRatio 0 1 = some 0 ∧
    axialRatio 0 0 = none ∧ axialRatio 1 0 = none := by
  norm_num [axialRatio]

theorem axialRatio_eq (bal : 2 * m * p + s = 0) (hp : p ≠ 0) :
    axialRatio s p = some m := by
  rw [axialRatio, ite_eq_right hp, Option.some.injEq, div_eq_iff (by positivity : 2*p ≠ 0)]
  linarith

/-- A common gain changes neither a reading nor a failure to read. -/
theorem axialRatio_gain (hg : g ≠ 0) (s p : ℝ) : axialRatio (g*s) (g*p) = axialRatio s p := by
  by_cases hp : p = 0
  · simp [axialRatio, hp]
  rw [axialRatio, axialRatio, ite_eq_right hp, ite_eq_right (mul_ne_zero hg hp), Option.some.injEq]
  field_simp

/-- A nonzero first input forces a nonzero mass and a well-defined
ratio. This implication uses the field equation through the balance. -/
theorem axialRatio_forced (bal : 2 * m * p + s = 0) (hs : s ≠ 0) :
    m ≠ 0 ∧ p ≠ 0 ∧ axialRatio s p = some m := by
  have h : 2 * m * p ≠ 0 := by rw [show 2 * m * p = -s by linarith]; exact neg_ne_zero.mpr hs
  have hp := right_ne_zero_of_mul h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h), hp, axialRatio_eq bal hp⟩

/-- If |b| exceeds the absolute error ε in the second input, the
reported value r comes with a finite a posteriori error bound.
Neither an a priori mass bound nor relative error is assumed. -/
theorem axialRatio_error (bal : 2 * m * p + s = 0)
    (ha : |a - s| ≤ δ) (hb : |b - p| ≤ ε) (gap : ε < |b|) :
    let r := -a / (2 * b)
    axialRatio a b = some r ∧ |m - r| ≤ (δ + 2 * |r| * ε) / (2 * (|b| - ε)) := by
  intro r
  have nz : b ≠ 0 := abs_pos.mp (((abs_nonneg _).trans hb).trans_lt gap)
  have e : 2 * r * b + a = 0 := by unfold r; field_simp; ring
  refine ⟨by rw [axialRatio, ite_eq_right nz],
    (le_div_iff₀ (by linarith : 0 < 2 * (|b| - ε))).mpr ?_⟩
  have d : |b| - ε ≤ |p| := by
    have u := abs_add_le (b - p) p
    rw [sub_add_cancel] at u
    linarith
  have z : 2 * (m-r) * p = (a-s) + 2*r*(b-p) := by linarith
  calc
    _ ≤ |m-r| * (2 * |p|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |2 * (m-r) * p| := by rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]; ring
    _ = |(a-s) + 2*r*(b-p)| := congrArg abs z
    _ ≤ |a-s| + |2*r*(b-p)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
      exact add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))

end Zitter.SelfField
