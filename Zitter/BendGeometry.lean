/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendSign

/-!
# Geometry of a bent Gaussian channel

A spatial curve (H(z),0,z) has slope T and length element C dz.
Choose T so that C has an elementary polynomial expression. The
spin is tangent to the curve and the local Pauli angle is half
the angle of the tangent with the z axis.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

private def rampBend (e L z : ℝ) :=
  (max (z - L) 0 ^ 2 + max (-z - L) 0 ^ 2) / e ^ 3

/-- Ratio of length along the channel to axial distance. -/
def bendStretch (e L z : ℝ) := 1 + rampBend e L z ^ 2

/-- The tangent to the channel is proportional to (T,0,1). -/
def bendSlope (e L z : ℝ) := rampBend e L z * √(2 + rampBend e L z ^ 2)

/-- The spin direction makes twice this angle with z. -/
def bendTilt (e L z : ℝ) := arctan (bendSlope e L z) / 2

private theorem rampBend_smooth (e L : ℝ) : ContDiff ℝ 1 (rampBend e L) := by
  have a : ContDiff ℝ 1 (fun z : ℝ => max (z - L) 0 ^ 2) :=
    (ramp_power_smooth 0).comp (contDiff_id.sub contDiff_const)
  have b : ContDiff ℝ 1 (fun z : ℝ => max (-z - L) 0 ^ 2) :=
    (ramp_power_smooth 0).comp (contDiff_id.neg.sub contDiff_const)
  exact (a.add b).div_const _

theorem bendStretch_pos (e L z : ℝ) : 0 < bendStretch e L z := by
  unfold bendStretch
  positivity

theorem bendStretch_smooth (e L : ℝ) : ContDiff ℝ 1 (bendStretch e L) :=
  contDiff_const.add ((rampBend_smooth e L).pow 2)

theorem bendSlope_smooth (e L : ℝ) : ContDiff ℝ 1 (bendSlope e L) := by
  have h := rampBend_smooth e L
  exact h.mul ((contDiff_const.add (h.pow 2)).sqrt (fun z => by
    change 2 + rampBend e L z ^ 2 ≠ 0
    positivity))

theorem bendTilt_smooth (e L : ℝ) : ContDiff ℝ 1 (bendTilt e L) :=
  (bendSlope_smooth e L).arctan.div_const _

theorem bend_center (e : ℝ) (h : |z| ≤ L) :
    bendStretch e L z = 1 ∧ bendSlope e L z = 0 ∧ bendTilt e L z = 0 := by
  have a : z - L ≤ 0 := sub_nonpos.mpr ((le_abs_self z).trans h)
  have b : -z - L ≤ 0 := sub_nonpos.mpr ((neg_le_abs z).trans h)
  have r : rampBend e L z = 0 := by simp [rampBend, max_eq_right a, max_eq_right b]
  simp [bendTilt, bendSlope, bendStretch, r]

theorem bendStretch_even (e L z : ℝ) : bendStretch e L (-z) = bendStretch e L z := by
  simp [bendStretch, rampBend, add_comm]

theorem bendStretch_right (hL : 0 ≤ L) (hz : 0 ≤ z) (e : ℝ) :
    bendStretch e L z = 1 + max (z - L) 0 ^ 4 / e ^ 6 := by
  have b : -z - L ≤ 0 := by linarith
  rw [bendStretch, rampBend, max_eq_right b]
  ring

theorem bendStretch_length (e L z : ℝ) :
    √(1 + bendSlope e L z ^ 2) = bendStretch e L z := by
  have eq : 1 + bendSlope e L z ^ 2 = bendStretch e L z ^ 2 := by
    rw [bendSlope, bendStretch, mul_pow, sq_sqrt (by positivity)]
    ring
  rw [eq, sqrt_sq (bendStretch_pos _ _ _).le]

theorem bendTilt_cos (e L z : ℝ) :
    cos (2 * bendTilt e L z) = 1 / bendStretch e L z := by
  rw [bendTilt, mul_div_cancel₀ _ two_ne_zero, cos_arctan, bendStretch_length]

theorem bendTilt_sin (e L z : ℝ) :
    sin (2 * bendTilt e L z) = bendSlope e L z / bendStretch e L z := by
  rw [bendTilt, mul_div_cancel₀ _ two_ne_zero, sin_arctan, bendStretch_length]

theorem bend_timing (he : 0 < e) (hL : e ≤ L) (z : ℝ) :
    deriv (bendAngle e) z * sin (bendTilt e L z) = 0 := by
  rcases le_or_gt |z| L with h|h
  · rw [(bend_center e h).2.2, sin_zero, mul_zero]
  rw [bendAngle_flat he (hL.trans_lt h), zero_mul]

/-- Differentiating C cos(2h) = 1 gives the amplitude correction. -/
theorem bendStretch_derivative (e L z : ℝ) :
    HasDerivAt (bendStretch e L)
      (2 * bendStretch e L z * deriv (bendTilt e L) z * bendSlope e L z) z := by
  have c := ((bendStretch_smooth e L).differentiable one_ne_zero z).hasDerivAt
  have h := ((bendTilt_smooth e L).differentiable one_ne_zero z).hasDerivAt
  have hc := bendStretch_pos e L z
  have one : (fun u => bendStretch e L u * cos (2 * bendTilt e L u)) = fun _ => 1 :=
    funext fun u => by rw [bendTilt_cos]; field_simp [(bendStretch_pos e L u).ne']
  have a := (c.mul (h.const_mul 2).cos)
  change HasDerivAt (fun u => bendStretch e L u * cos (2 * bendTilt e L u)) _ z at a
  rw [one] at a
  have k := a.unique (hasDerivAt_const z (1:ℝ))
  rw [bendTilt_sin, bendTilt_cos] at k
  field_simp at k
  convert c using 1
  linarith

theorem bendGeometry_examples :
    bendStretch 1 1 0 = 1 ∧ bendStretch 1 1 2 = 2 ∧
      bendSlope 1 1 2 ≠ 0 ∧ cos (2 * bendTilt 1 1 2) = 1 / 2 := by
  have h := bendStretch_right (L := 1) (z := 2) zero_le_one (by norm_num) 1
  norm_num at h
  refine ⟨(bend_center _ (by norm_num)).1, h, ?_, by rw [bendTilt_cos, h]⟩
  intro p
  have f := bendStretch_length 1 1 2
  norm_num [p,h] at f

end Zitter.SelfField
