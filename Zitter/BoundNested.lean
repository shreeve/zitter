/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFieldShift

/-!
# A second primitive of the finite-size potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {r : ℝ} {R : ℝ≥0}

/-- Integral of s times shellArea(s,R) from zero to r. A positive part
keeps both the value and derivative valid across a shell. -/
def nestedArea (r : ℝ) (R : ℝ≥0) : ℝ :=
  let t : ℝ := R
  t ^ 2 * r ^ 2 / 2 - 3 * t ^ 4 / 20 +
    positiveSq (t - r) * (t - r) * (3 * t ^ 2 + 9 * t * r + 8 * r ^ 2) / (20 * t)

theorem nested_inside (hr : 0 < r) (h : r ≤ (R : ℝ)) :
    nestedArea r R = 3 * r ^ 4 / 4 - 2 * r ^ 5 / (5 * R) := by
  have := hr.trans_le h
  simp only [nestedArea, positiveSq, max_eq_left (sub_nonneg.mpr h)]
  field_simp
  ring

theorem nested_outside (h : (R : ℝ) ≤ r) :
    nestedArea r R = (R : ℝ) ^ 2 * r ^ 2 / 2 - 3 * (R : ℝ) ^ 4 / 20 := by
  simp [nestedArea, positiveSq, max_eq_right (sub_nonpos.mpr h)]

theorem nested_range (hr : 0 < r) (R : ℝ≥0) :
    0 ≤ nestedArea r R ∧ nestedArea r R ≤ r ^ 4 := by
  rcases le_total r (R : ℝ) with h|h
  · rw [nested_inside hr h]
    have := hr.trans_le h
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_),
      (sub_le_self _ (by positivity)).trans (by linarith [pow_pos hr 4])⟩
    linarith only [mul_le_mul_of_nonneg_right h (pow_pos hr 4).le, pow_pos hr 5]
  rw [nested_outside h]
  have i := pow_le_pow_left₀ (NNReal.coe_nonneg R) h 2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left i (sq_nonneg (R : ℝ)),
      pow_nonneg (NNReal.coe_nonneg R) 4]
  linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg r), pow_pos hr 4,
    pow_nonneg (NNReal.coe_nonneg R) 4]

theorem nested_derivative (hr : 0 < r) (R : ℝ≥0) :
    HasDerivAt (fun s => nestedArea s R) (r * shellArea r R) r := by
  let t : ℝ := R
  have v := (hasDerivAt_id' r).pow 2
  have u := (hasDerivAt_id' r).const_sub t
  have j := ((v.const_mul (t ^ 2)).div_const 2).sub_const (3 * t ^ 4 / 20)
  have i := (((positiveSq_deriv (t - r)).comp r u).mul u).mul
    ((((hasDerivAt_id' r).const_mul (9 * t)).const_add (3 * t ^ 2)).add (v.const_mul 8))
  refine (j.add (i.div_const (20 * t))).congr_deriv ?_
  simp only [t, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, positiveSq]
  rcases le_total r (R : ℝ) with h|h
  · rw [area_inside hr h, max_eq_left (sub_nonneg.mpr h)]
    have := hr.trans_le h
    field_simp
    ring
  rw [area_outside h, max_eq_right (sub_nonpos.mpr h)]
  simp
  ring

theorem nested_measurable (r : ℝ) : Measurable (nestedArea r) := by
  unfold nestedArea positiveSq
  fun_prop

theorem nested_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    Integrable (nestedArea r) μ := by
  apply (integrable_const (r ^ 4)).mono' (nested_measurable r).aestronglyMeasurable
  filter_upwards with R
  rw [Real.norm_of_nonneg (nested_range hr R).1]
  exact (nested_range hr R).2

end Zitter.BoundElectron
