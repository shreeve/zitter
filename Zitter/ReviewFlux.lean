/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReviewWeight

/-!
# The integrated mass and the second order equation

Recover J from the weighted derivative. The nonlinear ODE becomes
the derivative of J. Conversely the same first-order system yields
the ODE and the boundary expression, with no change of normalization.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Integrated mass reconstructed from the derivative. -/
def rwFlux (s : ℝ) (P : ℝ → ℝ) (x : ℝ) := -(x ^ 2 * P x) / rwWeight s x

/-- Derivative reconstructed from the integrated mass at positive x.
Its assigned value at zero is immaterial. -/
def rwSlope (s : ℝ) (J : ℝ → ℝ) (x : ℝ) := -rwWeight s x * J x / x ^ 2

variable {s x : ℝ} {P J : ℝ → ℝ}

theorem rw_inverse (hx : 0 < x) (hw : 1 ≤ logScreen s x) :
    rwSlope s (rwFlux s P) x = P x ∧ rwFlux s (rwSlope s J) x = J x := by
  have hh := rw_weight_pos hx.le hw
  unfold rwSlope rwFlux
  constructor <;> field_simp

theorem rw_boundary (hx : 0 < x) (hw : 1 ≤ logScreen s x) (B : ℝ → ℝ) (J : ℝ → ℝ) :
    (logScreen s x - logSlope x) * B x + logScreen s x * x * rwSlope s J x = 0 ↔
      screenSource (logScreen s) B J x = 0 := by
  have hh := sub_pos.mpr ((rw_slope_range hx.le).2.trans_le hw)
  have hu := zero_lt_one.trans_le hw
  rw [show (logScreen s x - logSlope x) * B x + logScreen s x * x * rwSlope s J x =
    (logScreen s x - logSlope x) * screenSource (logScreen s) B J x by
      unfold screenSource rwSlope rwWeight screenWeight
      field_simp
      ring]
  exact mul_eq_zero_iff_left hh.ne'

theorem rw_flux_deriv (hx : 0 < x) (hw : 1 ≤ logScreen s x) {y : ℝ}
    (hd : HasDerivAt P (-(rwFirst s x * P x + rwWeight s x * y / (x + y ^ 2)) / x) x) :
    HasDerivAt (rwFlux s P) (x * y / (x + y ^ 2)) x := by
  have hh := rw_weight_pos hx.le hw
  have hp : 0 < x + y ^ 2 := by positivity
  refine (((((hasDerivAt_id' x).fun_pow 2).fun_mul hd).neg).fun_div
    (rw_weight_deriv hx hw) hh.ne').congr_deriv ?_
  simp only [Pi.neg_apply]
  norm_num
  field_simp
  ring

theorem rw_slope_deriv (hx : 0 < x) (hw : 1 ≤ logScreen s x) {y : ℝ}
    (hd : HasDerivAt J (x * y / (x + y ^ 2)) x) :
    HasDerivAt (rwSlope s J) (-(rwFirst s x * rwSlope s J x +
      rwWeight s x * y / (x + y ^ 2)) / x) x := by
  have hp : 0 < x + y ^ 2 := by positivity
  refine (((rw_weight_deriv hx hw).neg.fun_mul hd).fun_div
    ((hasDerivAt_id' x).fun_pow 2) (sq_pos_of_pos hx).ne').congr_deriv ?_
  unfold rwSlope
  simp only [Pi.neg_apply]
  norm_num
  field_simp
  ring

end Zitter.MassScale
