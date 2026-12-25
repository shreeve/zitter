/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSwingTail

/-!
# Controlling the third moment from a small energy shift
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r x : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.turn_angle (f : Fits m z V a) (hr : 0 < r) :
    (1 + root z) * density a.P a.Q r * turn z a.P a.Q r ≤ swing z a.P a.Q r ^ 2 ∧
    flow a.P a.Q r + root z * swing z a.P a.Q r ≤ z * density a.P a.Q r ∧
    swing z a.P a.Q r ≤ z * density a.P a.Q r := by
  have hz := f.charge
  have hu := f.subcritical
  have e := root_pos hz hu
  obtain ⟨q, b⟩ := f.lower _ hr
  have t : 0 ≤ turn z a.P a.Q r := by unfold turn; positivity
  have j := fixed_error hz hu q b
  rw [across, ← current_square_defect a.P a.Q r hz hu, ← turn_form hz hu] at j
  have k := (abs_le.mp (balance_abs a.P a.Q r)).2
  have v : 0 ≤ flow a.P a.Q r := (component_bounds hz hu (f.pos r hr) q b).1
  have i : (1 + root z) * (parallelPart z a.P a.Q r ^ 2 + tilt z a.P a.Q r ^ 2) =
      2 * density a.P a.Q r := by
    unfold parallelPart tilt density
    linear_combination (a.P r ^ 2 + a.Q r ^ 2) * ratio_balance hz hu
  refine ⟨?_, ?_, ?_⟩
  · have u : (1 + root z) * density a.P a.Q r ≤
        (1 + root z) * parallelPart z a.P a.Q r ^ 2 := by
      unfold turn at j
      linarith only [j, i, k]
    refine (mul_le_mul_of_nonneg_right u t).trans_eq ?_
    unfold turn swing
    ring
  · rw [swing_form hz hu]
    rw [turn_form hz hu] at t
    linarith only [mul_nonneg hz.le t, congrArg (· * flow a.P a.Q r) (root_sq hz hu)]
  · rw [swing_form hz hu]
    linarith only [mul_nonneg e.le v, mul_le_mul_of_nonneg_left k hz.le]

theorem swing_factor (hx : 0.00402 ≤ x) :
    0.0000285 * (x * (1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3)) ≤
      (1 - 110 * 0.0000285) * (0.00402 + 0.00003 * x) := by
  have p : 0 < x := by linarith
  rw [show x * (1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3) =
    x + 1 + 0.5 / x + 0.000228 / x ^ 2 by field_simp]
  have u := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num) hx
  have v := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.000228)
    (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 2)
  linarith only [u, v, p]

theorem turn_factor (hx : 0.031 ≤ x) :
    (2 * x - 0.062) * (1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3) ≤
      1.92 * (2 * x + 5) := by
  have p : 0 < x := by linarith
  have s : 0.000228 / x ^ 3 ≤ 0.008 / x ^ 2 := by field_simp; linarith only [hx]
  have i : (2 * x - 0.062) * (1 + 1 / x + 0.508 / x ^ 2) ≤ 1.92 * (2 * x + 5) := by
    field_simp
    linarith only [sq_nonneg (x - 0.063), sq_nonneg x, p, pow_pos p 3]
  apply le_trans _ i
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [show 0.508 / x ^ 2 = 0.5 / x ^ 2 + 0.008 / x ^ 2 by ring]
  linarith only [s]

end Zitter.BoundElectron
