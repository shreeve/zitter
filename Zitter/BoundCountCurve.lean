/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountBracket

/-!
# An explicit class of bounded position tests
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- A positive trial ratio with bounded range, nonnegative first
derivative, slope bounded by the average slope from zero, and
nonpositive second derivative. It need not fit any nucleus. -/
structure CountCurve (z : ℝ) (Y : ℝ → ℝ) : Prop where
  range : ∀ r, 0 < r → Y r ∈ Ioc 0 (ratio z)
  diff : ∀ r, 0 < r → DifferentiableAt ℝ Y r
  slope : ∀ r, 0 < r → 0 ≤ deriv Y r ∧ r * deriv Y r ≤ Y r
  bend : ∀ r, 0 < r → ∃ d, HasDerivAt (deriv Y) d r ∧ d ≤ 0

def testSin (Y : ℝ → ℝ) (r : ℝ) := 2 * Y r / (1 + Y r ^ 2)
def testCos (Y : ℝ → ℝ) (r : ℝ) := scalarPart (Y r)
def testRate (Y : ℝ → ℝ) (r : ℝ) := deriv Y r / (1 + Y r ^ 2)
def testField (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  -(m * testCos Y r + testSin Y r / r + testRate Y r)

variable {Y : ℝ → ℝ} {m z r k : ℝ}

theorem constant_curve (k z : ℝ) : CountCurve z (fun _ => k) ↔ k ∈ Ioc 0 (ratio z) := by
  refine ⟨fun h => h.range 1 one_pos, fun p => ⟨fun _ _ => p,
    fun _ _ => differentiableAt_const _, fun _ _ => ?_, fun r _ => ?_⟩⟩
  · simpa using p.1.le
  simp only [deriv_const']
  exact ⟨_, hasDerivAt_const r _, le_rfl⟩

theorem test_circle (Y : ℝ → ℝ) (r : ℝ) : testSin Y r ^ 2 + testCos Y r ^ 2 = 1 := by
  unfold testSin testCos scalarPart
  field_simp
  ring

theorem CountCurve.test_values (u : CountCurve z Y) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    0 < testSin Y r ∧ testSin Y r ≤ z ∧ testCos Y r ∈ Icc (root z) 1 ∧
    0 ≤ testRate Y r ∧ 2 * (r * testRate Y r) ≤ testSin Y r := by
  have q := scalarPart_bounds hz hu (Ioc_subset_Icc_self (u.range r hr))
  have i := u.slope r hr
  have w : 0 < Y r := (u.range r hr).1
  refine ⟨div_pos (by positivity) (by positivity), q.2.2, ⟨q.1, q.2.1⟩,
    div_nonneg i.1 (by positivity), ?_⟩
  unfold testRate testSin
  field_simp
  linarith only [i.2]

theorem CountCurve.test_derivs (u : CountCurve z Y) (hr : 0 < r) :
    HasDerivAt (testSin Y) (2 * testCos Y r * testRate Y r) r ∧
    HasDerivAt (testCos Y) (-2 * testSin Y r * testRate Y r) r ∧
    ∃ d, HasDerivAt (testRate Y) d r ∧ d ≤ 0 := by
  have t := (u.diff r hr).hasDerivAt
  have p : 0 < Y r := (u.range r hr).1
  have e := (t.pow 2).const_add 1
  have k : 0 < 1 + Y r ^ 2 := by positivity
  obtain ⟨d, g, a⟩ := u.bend r hr
  refine ⟨((t.const_mul 2).div e k.ne').congr_deriv ?_,
    ((scalarPart_deriv _).comp r t).congr_deriv ?_, _, g.div e k.ne', ?_⟩
  · simp only [testCos, testRate, scalarPart, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · unfold testRate testSin
    field_simp
    ring
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have := (u.slope r hr).1
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg a k.le).trans (by positivity))) (sq_nonneg _)

theorem CountCurve.test_field (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hr : 0 < r) :
    ∃ v, HasDerivAt (testField m Y) v r ∧ 0 ≤ v := by
  obtain ⟨i, j, _, d, k⟩ := u.test_derivs hr
  obtain ⟨y, _, b, c, a⟩ := u.test_values hz hu hr
  refine ⟨_, (((j.const_mul m).add (i.div (hasDerivAt_id' r) hr.ne')).add d).neg, neg_nonneg.mpr
    (add_nonpos (add_nonpos ?_ ?_) k)⟩
  · exact mul_nonpos_of_nonneg_of_nonpos hm.le (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) y.le) c)
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith only [a, mul_le_mul_of_nonneg_right b.2 (mul_nonneg hr.le c)]) (sq_nonneg _)

end Zitter.BoundElectron
