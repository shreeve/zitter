/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDetectors

/-!
# Transferring a first-order radial error to an absolute probability error
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {L t r R x y d : ℝ}

/-- Left multiplier before the crossing of the two equally normalized radial
densities. The right multiplier will be the constant R. -/
def innerTest (L t R x : ℝ) :=
  if t * R ≤ L + 2 then x * (1 + t * (x - R) / (L + 2)) else 0

/-- A derivative inequality to the left of a crossing. The exponent is L
and the decay rate is t. Only x > 0 is used. -/
theorem test_left (hl : 0 ≤ L) (hu : L < 2) (ht : 0 < t) (hr : 0 < r)
    (h : r < R) (hs : d ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (w : r * x ≤ (2 - L + t * r) * y) :
    ∃ A, HasDerivAt (innerTest L t R) A r ∧
    A * d + innerTest L t R r * ((L / r - t) * d + x) ≤
      (2 - L + t * R) * y + (L + 2 - t * R) / 2 * d := by
  have hp : 0 < L + 2 := by linarith
  have R' := hr.trans h
  have c : 0 < 2 - L + t * R := by linarith [mul_pos ht R']
  by_cases j : t * R ≤ L + 2
  · have f : innerTest L t R = fun x => x * (1 + t * (x - R) / (L + 2)) := by
      funext x
      simp [innerTest, j]
    rw [f]
    have v : HasDerivAt (fun x => x * (1 + t * (x - R) / (L + 2)))
        (1 + t * (r - R) / (L + 2) + r * t / (L + 2)) r := by
      have f' := (((hasDerivAt_id' r).sub_const R).const_mul t).div_const (L + 2)
      refine ((hasDerivAt_id' r).mul (f'.const_add 1)).congr_deriv ?_
      ring
    refine ⟨_, v, ?_⟩
    have m : r * (1 + t * (r - R) / (L + 2)) ≤ r := by
      have e : t * (r - R) / (L + 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le
          (sub_nonpos.mpr h.le)) hp.le
      nlinarith
    have q : (L + 2 - t * R) / 2 ≤ 1 + t * (r - R) / (L + 2) +
        r * t / (L + 2) + r * (1 + t * (r - R) / (L + 2)) * (L / r - t) := by
      field_simp
      linarith only [mul_nonneg hl (sub_nonneg.mpr j), show 0 ≤ t ^ 2 * r * (R - r) by
        have := sub_pos.mpr h; positivity]
    linarith only [mul_le_mul_of_nonpos_right q hs, mul_le_mul_of_nonneg_right m hx, w,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le ht.le) hy]
  · have f : innerTest L t R = fun _ => 0 := by funext x; simp [innerTest, j]
    rw [f]
    refine ⟨_, hasDerivAt_const r (0 : ℝ), ?_⟩
    have k : (L + 2 - t * R) / 2 ≤ 0 := by linarith
    linarith [mul_nonneg c.le hy, mul_nonneg_of_nonpos_of_nonpos k hs]

theorem test_right (hl : 0 ≤ L) (hu : L < 2) (hr : 0 < R)
    (h : R < r) (hs : 0 ≤ d) (hy : 0 ≤ y)
    (w : r * x ≤ (2 - L + t * r) * y) :
    R * ((L / r - t) * d + x) ≤ (2 - L + t * R) * y - (t * R - L) * d := by
  have hp := hr.trans h
  have u : R * x ≤ (2 - L + t * R) * y := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left w hr.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr h.le)) hy]
  have i : R * (L / r) ≤ L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h.le hl]
  linarith only [u, mul_le_mul_of_nonneg_right i hs]

end Zitter.BoundElectron
