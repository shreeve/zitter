/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnFlow

/-!
# A volume-weighted bound for the magnetic response of a filled sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r R : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- The weight vanishes quadratically at the edge. -/
def snBallWeight (R r : ℝ) :=
  r * (1 - min r R / R) ^ 2 *
    ((93 + 2 * (min r R / R) - 14 * (min r R / R) ^ 2) / 180)

theorem sn_ball_cont (R : ℝ) : Continuous (snBallWeight R) := by
  unfold snBallWeight
  fun_prop

theorem sn_ball_zero (p : 0 < R) (h : R ≤ r) : snBallWeight R r = 0 := by
  simp [snBallWeight, min_eq_right h, div_self p.ne']

theorem sn_ball_step (p : 0 < R) (hr : 0 < r) (h : r < R) :
    let x := r / R
    0 ≤ snBallWeight R r ∧
    HasDerivAt (snBallWeight R)
      ((1 - 3 / 2 * x + x ^ 3 / 2) * (2 - 49 / 45 * x) -
        0.3 * (3 / 2 * (1 - x ^ 2)) - snBallWeight R r * (2 / r)) r := by
  dsimp only
  have u : r / R < 1 := (div_lt_one p).mpr h
  have n := div_pos hr p
  constructor
  · rw [snBallWeight, min_eq_left h.le]
    have k : 0 ≤ 93 + 2 * (r / R) - 14 * (r / R) ^ 2 := by
      linarith only [n, pow_le_one₀ n.le u.le (n := 2)]
    positivity
  have d := hasDerivAt_id' r
  have i := d.div_const R
  have j := (d.mul ((i.const_sub 1).pow 2)).mul
    ((((i.const_mul 2).const_add 93).sub ((i.pow 2).const_mul 14)).div_const 180)
  refine (show HasDerivAt (snBallWeight R) _ r from
    j.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds h] with s hs
    simp only [snBallWeight, min_eq_left hs.le, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  · simp only [snBallWeight, min_eq_left h.le, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring

theorem Fits.sn_ball_current (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (p : 0 < R) (q : R ≤ 0.016)
    (v : ∀ r, 0 < r → r ≤ R → V r = -(z / (2 * R) * (3 - (r / R) ^ 2)))
    (hr : 0 < r) (u : r ≤ R) :
    let x := r / R
    z ^ 2 * ((1 - 3 / 2 * x + x ^ 3 / 2) * (2 - 49 / 45 * x)) * density a.P a.Q r ≤
      missing z V r * (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r) := by
  let x := r / R
  have j := filled_ratio_current hz (f.pos _ hr) (f.lower _ hr).1
    (div_pos hr p) (f.sn_filled_ratio hz p q v hr u)
  have t := missing_strength hr (f.bounds r hr)
  have w : missing z V r = z * (1 - 3 / 2 * x + x ^ 3 / 2) := by
    rw [missing, effective, v r hr u]
    unfold x
    field_simp
    ring
  have i := mul_le_mul_of_nonneg_left j (show 0 ≤ missing z V r from t.1)
  rw [w] at i
  dsimp only
  rw [w, swing_form f.charge f.subcritical, density, balance, flow]
  unfold x at *
  linarith only [i]

end Zitter.BoundElectron
