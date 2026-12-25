/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityPositive

/-!
# The relative phase after removal of the local Coulomb rotation
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


def relative (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) := G r - F r - arctan (k / r)

def speed (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :=
  2 * sin (G r + F r) * (sin (relative k F G r) / cos (arctan (k / r))) + k / (r^2 + k^2)

theorem tilt_limit (k : ℝ) : Tendsto (fun r => arctan (k / r)) atTop (𝓝 0) := by
  simpa using! (continuous_arctan.tendsto _).comp
    ((tendsto_const_nhds (x := k)).div_atTop tendsto_id)

theorem sine_ratio (x a : ℝ) : sin (x - arctan a) / cos (arctan a) = sin x - a * cos x := by
  have h := tan_arctan a
  rw [tan_eq_sin_div_cos,div_eq_iff (cos_arctan_pos _).ne'] at h
  rw [sin_sub,h,div_eq_iff (cos_arctan_pos _).ne']
  ring

theorem relative_sign (hk : 0 < k) (F G : ℝ → ℝ) (r : ℝ) :
    response k F G r < 0 ↔ 0 < sin (relative k F G r) := by
  have h : response k F G r = -product k F G r / k *
      (sin (relative k F G r) / cos (arctan (k/r))) := by
    change wedge k F G r / k + overlap k F G r / r = _
    rw [wedge_eq,overlap_eq,relative,sine_ratio]
    simp only [div_eq_mul_inv]
    linear_combination -(product k F G r * cos (G r - F r) * r⁻¹) * mul_inv_cancel₀ hk.ne'
  rw [h]
  have p := div_neg_of_neg_of_pos (neg_lt_zero.mpr (product_pos k F G r)) hk
  exact ⟨fun j => lt_of_not_ge (fun i => j.not_ge
      (mul_nonneg_of_nonpos_of_nonpos p.le (div_nonpos_of_nonpos_of_nonneg i
        (cos_arctan_pos _).le))),
    fun j => mul_neg_of_neg_of_pos p (div_pos j (cos_arctan_pos _))⟩

theorem relative_algebra (k e : ℝ) (V : ℝ → ℝ) (r x y : ℝ) :
    phaseField (-k) e V r y - phaseField k e V r x =
      2 * sin (y + x) * (sin (y - x) - (k/r) * cos (y - x)) := by
  unfold phaseField
  rw [show 2*y = (y+x)+(y-x) by ring,show 2*x = (y+x)-(y-x) by ring,
    cos_add (y+x),sin_add (y+x),cos_sub (y+x),sin_sub (y+x)]
  ring

theorem Pair.relative_step (h : Pair k e V F G) (hr : 0 < r) :
    HasDerivAt (relative k F G) (speed k F G r) r := by
  have d := (hasDerivAt_const r k).div (hasDerivAt_id' r) hr.ne'
  refine (((h.minus.step r hr).sub (h.plus.step r hr)).sub
    ((hasDerivAt_arctan _).comp r d)).congr_deriv ?_
  rw [relative_algebra,speed,relative,sine_ratio]
  simp only [Pi.div_apply]
  have i := h.pos
  field_simp
  ring

end Zitter.BoundElectron.Parity
