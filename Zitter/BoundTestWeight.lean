/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountCurve

/-!
# An explicit test weight and its uniform range
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {Y : ℝ → ℝ} {m z r : ℝ}

def testScale (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) := testSin Y r + m * r * testCos Y r
def testAux (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) := r * testSin Y r / (2 * testScale m Y r)
def testSlope (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  (testSin Y r ^ 2 + 2 * (m * r) * (r * testRate Y r)) / (2 * testScale m Y r ^ 2)
def testWeight (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  4 / 3 * (1 / 2 + m * r / testScale m Y r - testSlope m Y r)

theorem CountCurve.test_scale (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hr : 0 < r) :
    0 < testScale m Y r ∧ testSin Y r ≤ testScale m Y r ∧ m * r * root z ≤ testScale m Y r := by
  have k := u.test_values hz hu hr
  have a := (root_pos hz hu).trans_le k.2.2.1.1
  exact ⟨add_pos k.1 (by positivity), le_add_of_nonneg_right (by positivity),
    (mul_le_mul_of_nonneg_left k.2.2.1.1 (mul_pos hm hr).le).trans (le_add_of_nonneg_left k.1.le)⟩

theorem CountCurve.aux_deriv (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hr : 0 < r) : HasDerivAt (testAux m Y) (testSlope m Y r) r := by
  obtain ⟨i, j, _⟩ := u.test_derivs hr
  have t := hasDerivAt_id' r
  have k := (u.test_scale hm hz hu hr).1
  have e := i.fun_add ((t.const_mul m).fun_mul j)
  refine ((t.fun_mul i).div (e.const_mul 2) (mul_pos two_pos k).ne').congr_deriv ?_
  unfold testSlope
  unfold testScale at k ⊢
  field_simp
  linear_combination 2 * m * r ^ 2 * testRate Y r /
    (testSin Y r + m * r * testCos Y r) ^ 2 * test_circle Y r

theorem testWeight_form (m : ℝ) (Y : ℝ → ℝ) (hr : 0 < r) :
    testWeight m Y r = countForm m 0 (testField m Y) (testSin Y) (testCos Y) r := by
  have h : r * (0 - testField m Y r) - (testSin Y r + m * r * testCos Y r) =
      r * testRate Y r := by unfold testField; field_simp; ring
  simp only [testWeight, testSlope, testScale, countForm, h]

theorem CountCurve.test_cont (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) : ContinuousOn (testWeight m Y) (Ioi 0) := by
  intro r hr
  have e := (u.test_scale hm hz hu hr).1.ne'
  obtain ⟨i, j, _, d, _⟩ := u.test_derivs hr
  have h := i.continuousAt
  have c := d.continuousAt
  have v : ContinuousAt (testScale m Y) r :=
    h.add ((continuousAt_const.mul continuousAt_id).mul j.continuousAt)
  apply ContinuousAt.continuousWithinAt
  unfold testWeight testSlope
  fun_prop (disch := positivity)

theorem CountCurve.test_weight (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    MagneticWeight m (weightCap (root z)) (testWeight m Y) := by
  refine ⟨u.test_cont hm hz hu, ?_, testAux m Y, ?_⟩
  · intro r hr
    have k := u.test_scale hm hz hu hr
    have i := k.1
    obtain ⟨s, _, _, d, h⟩ := u.test_values hz hu hr
    have q := root_pos hz hu
    have v := (div_le_div_iff₀ i q).mpr (show m * r * root z ≤ 1 * testScale m Y r by
      simpa only [one_mul] using k.2.2)
    have w : testSlope m Y r ≤ 1 / 2 + m * r / testScale m Y r := by
      rw [testSlope]
      field_simp
      linarith only [pow_le_pow_left₀ s.le k.2.1 2, mul_le_mul_of_nonneg_left
        (h.trans k.2.1) (mul_pos hm hr).le, mul_pos (mul_pos hm hr) i]
    have n : 0 ≤ testSlope m Y r := by unfold testSlope; positivity
    unfold testWeight weightCap
    constructor <;> linarith only [v, w, n]
  intro r hr
  have k := u.test_scale hm hz hu hr
  have i := k.1
  have s := (u.test_values hz hu hr).1
  refine ⟨⟨by unfold testAux; positivity, ?_⟩, m * r / testScale m Y r, _,
    u.aux_deriv hm hz hu hr, by positivity, ?_, rfl⟩
  · rw [testAux, div_le_div_iff₀ (by positivity) two_pos]
    linarith only [mul_le_mul_of_nonneg_left k.2.1 hr.le]
  rw [show 1 - 2 * testAux m Y r / r = m * r * testCos Y r / testScale m Y r by
    rw [testAux]
    field_simp
    unfold testScale
    ring, testAux]
  field_simp
  linear_combination -test_circle Y r

end Zitter.BoundElectron
