/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTestWeight

/-!
# Certifying the variation of the explicit position tests
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {Y : ℝ → ℝ} {m z r : ℝ}

theorem CountCurve.weight_increasing (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hg : 1 / 2 ≤ root z) (hr : 0 < r) :
    ∃ v, HasDerivWithinAt (fun r => testWeight m Y r + 4 / 3 * (z / root z * Y r)) v
      (Ici r) r ∧ 0 ≤ v := by
  obtain ⟨s, i, c, d, a⟩ := u.test_values hz hu hr
  obtain ⟨j, k, _⟩ := u.test_derivs hr
  obtain ⟨w, t, l⟩ := u.test_field hm hz hu hr
  have b : r * testRate Y r ≤ z * testCos Y r := by
    linarith only [mul_le_mul_of_nonneg_left (hg.trans c.1) hz.le, a, i]
  have e : r * testRate Y r =
      r * (0 - testField m Y r) - (testSin Y r + m * r * testCos Y r) := by
    unfold testField
    field_simp
    ring
  have h := countForm_right hr t.hasDerivWithinAt (test_circle Y r)
    (m := m) (u.test_scale hm hz hu hr).1 e
    (by rwa [mul_div_cancel_left₀ _ hr.ne']) (by rwa [mul_div_cancel_left₀ _ hr.ne'])
  have q := h.congr_of_eventuallyEq (f₁ := testWeight m Y)
    (by filter_upwards [self_mem_nhdsWithin] with x hx using
          testWeight_form m Y (hr.trans_le hx)) (testWeight_form m Y hr)
  refine ⟨_, q.fun_add (((u.diff r hr).hasDerivAt.const_mul (z / root z)).const_mul
    (4 / 3)).hasDerivWithinAt, ?_⟩
  have v := count_drift_bound hm hr i (root_pos hz hu) c.1 s
    (mul_nonneg (sq_nonneg r) l) (mul_nonneg hr.le d) b (test_circle Y r)
  rw [mul_div_cancel_left₀ _ hr.ne'] at v
  have p : testRate Y r ≤ deriv Y r := div_le_self (u.slope _ hr).1
    (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [v, mul_le_mul_of_nonneg_left p (div_pos hz (root_pos hz hu)).le]

theorem CountCurve.cumulative (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hg : 1 / 2 ≤ root z) : CumulativeWeight m z (testWeight m Y) := by
  have a := root_pos hz hu
  have p := (div_pos hz a).le
  have c : ContinuousOn (fun r => 4 / 3 * (z / root z * Y r)) (Ioi 0) := fun r hr =>
    (continuousAt_const.mul (continuousAt_const.mul
      (u.diff _ hr).continuousAt)).continuousWithinAt
  refine ⟨u.test_weight hm hz hu, _, c, ?_, ?_, increasing_right
    ((u.test_cont hm hz hu).add c) (fun _ hr => u.weight_increasing hm hz hu hg hr)⟩
  · intro r hr
    have b := u.range r hr
    have h : z / root z * ratio z = 1 / root z - 1 := by
      rw [div_mul_eq_mul_div, ratio_left hz hu, sub_div, div_self a.ne']
    exact ⟨mul_nonneg (by norm_num) (mul_nonneg p b.1.le), mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left b.2 p).trans_eq h) (by norm_num)⟩
  have i := increasing_right (F := Y)
    (fun _ hr => (u.diff _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => ⟨_, (u.diff _ hr).hasDerivAt.hasDerivWithinAt, (u.slope _ hr).1⟩)
  exact fun _ hr _ hs v => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (i hr hs v) p) (by norm_num)

end Zitter.BoundElectron
