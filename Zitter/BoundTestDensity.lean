/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExplicitTests

/-!
# Trial probability by integrating a scalar logarithmic derivative
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {Y : ℝ → ℝ} {m z r : ℝ}

def testLogSlope (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  2 * testCos Y r / r - 2 * m * testSin Y r

def testDensity (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  exp (∫ x in (1 : ℝ)..r, testLogSlope m Y x)

def testLaw (m : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  testDensity m Y r / (∫ x in Ioi (0 : ℝ), testDensity m Y x)

theorem CountCurve.test_density_deriv (u : CountCurve z Y) (m : ℝ) (hr : 0 < r) :
    HasDerivAt (testDensity m Y) (testDensity m Y r * testLogSlope m Y r) r := by
  have c : ContinuousOn (testLogSlope m Y) (Ioi 0) := by
    intro x hx
    obtain ⟨i, j, _⟩ := u.test_derivs hx
    exact (((continuousAt_const.mul j.continuousAt).div continuousAt_id
      (mem_Ioi.mp hx).ne').sub (continuousAt_const.mul i.continuousAt)).continuousWithinAt
  have s : uIcc 1 r ⊆ Ioi (0 : ℝ) := fun _ h => (lt_min one_pos hr).trans_le h.1
  exact (intervalIntegral.integral_hasDerivAt_right (c.mono s).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi r hr) (c.continuousAt (lt_mem_nhds hr))).exp

theorem CountCurve.test_inner (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (hr : 0 < r) (p : r ≤ 1) : testDensity m Y r ≤ exp (2 * m) * exp (-(2 * m) * r) := by
  let H := fun t => testDensity m Y t * exp (2 * m * t)
  have i : MonotoneOn H (Ioi 0) := by
    apply increasing_right
    · intro t ht
      exact ((u.test_density_deriv m ht).mul
        (((hasDerivAt_id' t).const_mul (2 * m)).exp)).continuousAt.continuousWithinAt
    intro t ht
    refine ⟨_, ((u.test_density_deriv m ht).mul
      (((hasDerivAt_id' t).const_mul (2 * m)).exp)).hasDerivWithinAt, ?_⟩
    obtain ⟨_, b, c, _⟩ := u.test_values hz hu ht
    have a := (root_pos hz hu).trans_le c.1
    have g : 0 ≤ testLogSlope m Y t + 2 * m := by
      unfold testLogSlope
      linarith only [div_pos (mul_pos two_pos a) ht, mul_le_mul_of_nonneg_left
        (b.trans hu.le) hm.le]
    linarith only [mul_nonneg (mul_pos (show 0 < testDensity m Y t from exp_pos _)
      (exp_pos (2 * m * t))).le g]
  have v := i hr (mem_Ioi.mpr one_pos) p
  simp only [H, show testDensity m Y 1 = 1 by simp [testDensity], one_mul, mul_one] at v
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact v

theorem CountCurve.test_outer (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    ∃ K c, 0 < K ∧ 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      testDensity m Y r ≤ K * (r ^ 2 * exp (-c * r)) := by
  let c := 2 * m * Y 1
  have p : 0 < Y 1 := (u.range _ one_pos).1
  have h : MonotoneOn Y (Ioi 0) := increasing_right
    (fun _ hr => (u.diff _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => ⟨_, (u.diff _ hr).hasDerivAt.hasDerivWithinAt, (u.slope _ hr).1⟩)
  let W (r : ℝ) := r ^ 2 * exp (-c * r)
  have w (r : ℝ) (hr : 0 < r) : 0 < W r := by unfold W; positivity
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt W ((2 / r - c) * W r) r := by
    refine (((hasDerivAt_id' r).pow 2).mul
      (((hasDerivAt_id' r).const_mul (-c)).exp)).congr_deriv ?_
    simp only [W, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  let Z := fun r => testDensity m Y r / W r
  have t (r : ℝ) (hr : 0 < r) :
      HasDerivAt Z ((testLogSlope m Y r - (2 / r - c)) * (testDensity m Y r / W r)) r := by
    refine ((u.test_density_deriv m hr).fun_div (d r hr) (w r hr).ne').congr_deriv ?_
    have := w r hr
    field_simp
  have dec : AntitoneOn Z (Ici 1) := by
    apply downstream one_pos t
    intro r hr
    have a := one_pos.trans_le hr
    have b := h (mem_Ioi.mpr one_pos) a hr
    have i : Y r < 1 := (u.range _ a).2.trans_lt (ratio_lt_one hz hu)
    have j : Y r ≤ testSin Y r := by
      rw [testSin, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (p.trans_le b).le (show 0 ≤ 1 - Y r ^ 2 by nlinarith)]
    have k := (u.test_values hz hu a).2.2.1.2
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_)
      (div_pos (exp_pos _) (w _ a)).le
    unfold testLogSlope c
    exact sub_le_sub (div_le_div_of_nonneg_right (by linarith only [k]) a.le)
      (mul_le_mul_of_nonneg_left (b.trans j) (by positivity))
  exact ⟨Z 1, c, div_pos (exp_pos _) (w 1 one_pos), by unfold c; positivity,
    fun r h => (div_le_iff₀ (w r (one_pos.trans_le h))).mp (dec (mem_Ici.mpr le_rfl) h h)⟩

end Zitter.BoundElectron
