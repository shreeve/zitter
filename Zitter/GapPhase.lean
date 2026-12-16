/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapSlope

/-!
# Phase of the nonlinear gap equation

The phase is measured in units of log squared momentum. Its exact
derivative is one in those units minus a nonnegative remainder.
This controls the error in the oscillatory ultraviolet approximation
without replacing the nonlinear equation by a linear one.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a L k w B x : ℝ} {M P : ℝ → ℝ}

/-- Phase coordinate for the negative logarithmic slope w with
positive frequency k = √(a − 1/4). -/
def gapPhase (k w : ℝ) : ℝ := (arctan ((w - 1 / 2) / k) + π / 2) / k

theorem gapPhase_pos (hk : 0 < k) (w : ℝ) : 0 < gapPhase k w :=
  div_pos (by linarith [neg_pi_div_two_lt_arctan ((w - 1 / 2) / k)]) hk

theorem gapPhase_top (hk : 0 < k) : gapPhase k 1 = (π - arctan (2 * k)) / k := by
  unfold gapPhase
  rw [show (1 - 1 / 2) / k = (2 * k)⁻¹ by ring, arctan_inv_of_pos (by positivity)]
  ring

/-- Control the reciprocal phase denominator by elapsed phase squared.
This bound stays useful as k tends to zero. -/
theorem gapPhase_delay (hk : 0 < k) (w : ℝ) :
    1 / ((w - 1 / 2) ^ 2 + k ^ 2) ≤ gapPhase k w ^ 2 := by
  let z := (w - 1 / 2) / k
  have ha : 0 ≤ arctan z + π / 2 := by linarith [neg_pi_div_two_lt_arctan z]
  have he := sin_le ha
  rw [sin_add_pi_div_two] at he
  have hp : 0 ≤ cos (arctan z) := by rw [cos_arctan]; positivity
  have hd : 0 < (w - 1 / 2) ^ 2 + k ^ 2 := by positivity
  calc
    _ = cos (arctan z) ^ 2 / k ^ 2 := by
      rw [cos_sq_arctan]
      unfold z
      field_simp
      ring
    _ ≤ (arctan z + π / 2) ^ 2 / k ^ 2 := by gcongr
    _ = gapPhase k w ^ 2 := (div_pow _ _ _).symm

theorem LadderGap.phase_deriv (h : LadderGap (fun _ => a) L B M P)
    (hk : 0 < k) (ha : a = 1 / 4 + k ^ 2) (hx : x ∈ Ioo 0 L) (hm : 0 < M x) :
    HasDerivAt (fun t => gapPhase k (-P t / (t * M t)))
      ((1 - a * (M x ^ 2 / (x + M x ^ 2)) *
        (1 / ((-P x / (x * M x) - 1 / 2) ^ 2 + k ^ 2))) / x) x := by
  have hp := hx.1
  have hd : 0 < x + M x ^ 2 := by positivity
  have he := (((((h.slope_deriv hx hm).sub_const (1 / 2)).div_const k).arctan).add_const
    (π / 2)).div_const k
  refine he.congr_deriv ?_
  change (1 / (1 + ((-P x / (x * M x) - 1 / 2) / k) ^ 2) *
    ((((-P x / (x * M x) - 1 / 2) ^ 2 - 1 / 4 + a * x / (x + M x ^ 2)) / x) / k)) / k = _
  generalize -P x / (x * M x) = r
  have hr : 0 < (r - 1 / 2) ^ 2 + k ^ 2 := by positivity
  rw [ha]
  field_simp
  ring

end Zitter.MassScale
