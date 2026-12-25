/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEnvelope

/-!
# Charge and current terms in the conventional energy subtraction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r L : ℝ} {V P Q : ℝ → ℝ}

/-- The nonnegative local difference between the actual direction of
the two components and the direction for the point nuclear charge. -/
def turn (z : ℝ) (P Q : ℝ → ℝ) (r : ℝ) := (1 + root z) * tilt z P Q r ^ 2

def swing (z : ℝ) (P Q : ℝ → ℝ) (r : ℝ) :=
  (1 + root z) * tilt z P Q r * parallelPart z P Q r

theorem turn_form (hz : 0 < z) (hu : z < 1) (P Q : ℝ → ℝ) (r : ℝ) :
    turn z P Q r = density P Q r - root z * balance P Q r - z * flow P Q r := by
  rw [current_square_defect P Q r hz hu, turn, tilt, sub_sq_comm]

theorem swing_form (hz : 0 < z) (hu : z < 1) (P Q : ℝ → ℝ) (r : ℝ) :
    swing z P Q r = z * balance P Q r - root z * flow P Q r := by
  unfold swing tilt parallelPart balance flow
  linear_combination (P r ^ 2 - Q r ^ 2) * ratio_right z + P r * Q r * ratio_balance hz hu

theorem swing_limit (hz : 0 < z) (hu : z < 1) (q : 0 ≤ Q r)
    (b : Q r ≤ ratio z * P r) :
    (1 - root z) * swing z P Q r ≤ z * (balance P Q r - root z * density P Q r) := by
  have e := fixed_error hz hu q b
  rw [across, ← current_square_defect P Q r hz hu] at e
  rw [swing_form hz hu]
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_left e
    (mul_nonneg (root_pos hz hu).le (sub_nonneg.mpr (root_lt_one hz hu).le)),
    congrArg (· * (root z * (density P Q r - balance P Q r))) (root_sq hz hu)]

theorem Radial.turn_deriv (h : Radial m E V P Q) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    HasDerivAt (fun s => s * turn z P Q s)
      ((1 - 2 * root z + 2 * m * z * r) * turn z P Q r +
        2 * ((z - effective V r) - (E - m * root z) * r) * swing z P Q r) r := by
  refine ((hasDerivAt_id' r).mul (((h.tilt_deriv hz hu hr).pow 2).const_mul
    (1 + root z))).congr_deriv ?_
  simp only [turn, swing, Pi.pow_apply, effective, Nat.cast_ofNat, Nat.reduceSub, pow_one, point]
  field_simp
  ring

theorem swing_charge (hz : 0 < z) (hu : z < 1) (hl : 0 < L)
    (p : 0 < P r) (q : 0 ≤ Q r) :
    2 * swing z P Q r + (2 * root z - 1 - 2 * L) * flow P Q r ≤ 2 * z * density P Q r := by
  rw [swing_form hz hu, density, balance]
  have i : 0 ≤ (1 + 2 * L) * flow P Q r := by unfold flow; positivity
  linarith only [i, mul_nonneg hz.le (sq_nonneg (Q r))]

end Zitter.BoundElectron
