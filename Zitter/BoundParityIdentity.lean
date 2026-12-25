/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityStart

/-!
# Two ways to evaluate the comparison current
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem free_eq (k e : ℝ) (V F G : ℝ → ℝ) (r : ℝ) :
    freePart k e V F G r = (cos (2 * F r) - e + V r) * overlap k F G r +
      sin (2 * F r) * wedge k F G r := by
  have h : large (-k) G r * large k F r - small (-k) G r * small k F r =
      cos (2 * F r) * overlap k F G r + sin (2 * F r) * wedge k F G r := by
    rw [overlap_eq,wedge_eq]
    have j := cos_add (2 * F r) (G r - F r)
    rw [show 2 * F r + (G r - F r) = G r + F r by ring,cos_add] at j
    unfold product large small
    linear_combination exp (logLength (-k) G r) * exp (logLength k F r) * j
  rw [freePart,base,h]
  unfold overlap
  ring

theorem flux_eq (k e : ℝ) (V Z F G : ℝ → ℝ) (r : ℝ) :
    flux k e V Z F G r = (Z r / k + sin (2 * F r)) * wedge k F G r +
      (cos (2 * F r) - e + V r + Z r / r) * overlap k F G r := by
  change freePart k e V F G r + (wedge k F G r / k + overlap k F G r / r) * Z r = _
  rw [free_eq]
  ring

theorem flux_turn (e : ℝ) (V Z F G : ℝ → ℝ) (hk : 0 < k) (r : ℝ) :
    flux k e V Z F G r = (Z r + k * sin (2 * F r)) * response k F G r -
      phaseField k e V r (F r) * overlap k F G r := by
  rw [flux_eq,phaseField]
  change _ = _ * (wedge k F G r / k + overlap k F G r / r) - _
  simp only [div_eq_mul_inv]
  linear_combination -(sin (2 * F r) * wedge k F G r) * mul_inv_cancel₀ hk.ne'

theorem not_both (w : response k F G r = 0) (hk : 0 < k) : overlap k F G r ≠ 0 := by
  intro i
  change wedge k F G r / k + overlap k F G r / r = 0 at w
  rw [i,zero_div,add_zero,div_eq_zero_iff] at w
  have t := w.resolve_right hk.ne'
  rw [wedge_eq] at t
  rw [overlap_eq] at i
  have p := (product_pos k F G r).ne'
  have j := sin_sq_add_cos_sq (G r - F r)
  simp [(mul_eq_zero.mp t).resolve_left (neg_ne_zero.mpr p),
    (mul_eq_zero.mp i).resolve_left p] at j

end Zitter.BoundElectron.Parity
