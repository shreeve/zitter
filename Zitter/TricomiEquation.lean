/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiIntegral

/-!
# Kummer's equation from a vanishing boundary term

The derivative of t^p (1+t)^(q+1) exp(-w t) integrates to zero.
Express the resulting second-order relation using the next two
moments of the positive density.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {p q w t : ℝ}

private def boundary (p q w t : ℝ) := t ^ p * (1 + t) ^ (q + 1) * exp (-w * t)

private theorem boundary_deriv (p q w : ℝ) (ht : 0 < t) :
    HasDerivAt (boundary p q w)
      (p * tricomiDensity p q w t + (p + q + 1 - w) * tricomiDensity (p + 1) q w t -
        w * tricomiDensity (p + 1 + 1) q w t) t := by
  have h1 := (hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')
  have hp : 0 < 1 + t := by linarith
  have h2 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := q + 1) (Or.inl hp.ne')
  have h3 := ((hasDerivAt_id' t).const_mul (-w)).exp
  refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
  rw [tricomi_next ht (p + 1), tricomi_next ht p]
  simp only [tricomiDensity, add_sub_cancel_right]
  have he : t ^ p = t ^ (p - 1) * t := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
  rw [he, Real.rpow_add_one hp.ne']
  ring

private theorem boundary_end (hq : 0 ≤ q) (hw : 0 < w) (p : ℝ) :
    Tendsto (boundary p q w) atTop (𝓝 0) := by
  have hi := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + (q + 1)) w hw).const_mul
    ((2 : ℝ) ^ (q + 1))
  rw [mul_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold boundary
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hp := zero_lt_one.trans_le ht
    have he := Real.rpow_le_rpow (by positivity)
      (by linarith : 1 + t ≤ 2 * t) (by linarith : 0 ≤ q + 1)
    rw [Real.mul_rpow (by norm_num) hp.le] at he
    unfold boundary
    rw [Real.rpow_add hp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (Real.rpow_pos_of_pos hp p).le) (exp_pos _).le).trans_eq (by ring)

/-- Kummer's differential equation with parameters p and p+q+1.
The next moment is the negative derivative, and the one after it
is the second derivative. -/
theorem tricomi_equation (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 < w) :
    p * tricomi p q w + (p + q + 1 - w) * tricomi (p + 1) q w -
      w * tricomi (p + 1 + 1) q w = 0 := by
  have c : ContinuousWithinAt (boundary p q w) (Ici 0) 0 := by
    have hc : Continuous (fun t : ℝ => t ^ p) := continuous_id.rpow_const (fun _ => Or.inr hp.le)
    have hd : Continuous (fun t : ℝ => (1 + t) ^ (q + 1)) :=
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    exact ((hc.mul hd).mul (show Continuous (fun t => exp (-w * t)) by fun_prop)).continuousWithinAt
  let H (t : ℝ) := p * tricomiDensity p q w t +
    (p + q + 1 - w) * tricomiDensity (p + 1) q w t
  have i := (tricomi_integrable hp hq hw).const_mul p
  have j := (tricomi_integrable (by linarith : 0 < p + 1) hq hw).const_mul (p + q + 1 - w)
  have k := (tricomi_integrable (by linarith : 0 < p + 1 + 1) hq hw).const_mul w
  have hi : IntegrableOn H (Ioi 0) := i.add j
  have he := integral_Ioi_of_hasDerivAt_of_tendsto c
    (fun t ht => boundary_deriv p q w (show 0 < t from ht)) (hi.sub k) (boundary_end hq hw p)
  rw [integral_sub hi k] at he
  unfold H at he
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_const_mul] at he
  simpa [boundary, Real.zero_rpow hp.ne', tricomi] using he

end Zitter.MassScale
