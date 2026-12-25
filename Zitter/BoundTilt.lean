/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDual

/-!
# Rotating to the point-charge spinor direction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r : ℝ} {V P Q : ℝ → ℝ}

/-- Positive parallel component in the Coulomb frame. -/
def parallelPart (z : ℝ) (P Q : ℝ → ℝ) (r : ℝ) := P r + ratio z * Q r

/-- With the opposite sign from across this is nonnegative for comparison
with the point ion of the given nuclear charge. -/
def tilt (z : ℝ) (P Q : ℝ → ℝ) (r : ℝ) := ratio z * P r - Q r

theorem frame_sign (hz : 0 < z) (u : 0 < P r) (v : 0 ≤ Q r)
    (b : Q r ≤ ratio z * P r) :
    0 < parallelPart z P Q r ∧ 0 ≤ tilt z P Q r ∧
    tilt z P Q r ≤ ratio z * parallelPart z P Q r := by
  unfold tilt parallelPart
  have := ratio_pos hz
  exact ⟨by positivity, sub_nonneg.mpr b, by nlinarith [mul_nonneg (sq_nonneg (ratio z)) v]⟩

theorem Radial.parallel_deriv (h : Radial m E V P Q) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    HasDerivAt (parallelPart z P Q)
      ((root z / r - m * z) * parallelPart z P Q r + mixing m E z V r * tilt z P Q r) r := by
  have eq : along m z P Q 0 = parallelPart z P Q := by
    funext x
    simp [along, parallelPart]
  simpa only [eq, across, tilt, ← neg_sub (ratio z * P r), mul_neg, sub_neg_eq_add]
    using h.along_deriv hz hu 0 hr

theorem Radial.tilt_deriv (h : Radial m E V P Q) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    HasDerivAt (tilt z P Q)
      ((V r - point z r - (E - m * root z)) * parallelPart z P Q r -
        (root z / r - m * z) * tilt z P Q r) r := by
  refine (((h.upper r hr).const_mul (ratio z)).sub (h.lower r hr)).congr_deriv ?_
  unfold tilt parallelPart point
  field_simp
  linear_combination -(m * r * P r + Q r) * ratio_left hz hu +
    (P r - m * r * Q r) * ratio_right z

/-- The logarithmic derivative of the product of the parallel component
and the exact Coulomb radial function is at most 2/r - m z. -/
theorem mixing_upper (he : E < m) (hz : 0 < z) (hu : z < 1)
    (hr : 0 < r) (v : point z r ≤ V r) :
    mixing m E z V r * ratio z ≤ m * z + 2 * (1 - root z) / r := by
  have w : mixing m E z V r ≤ m * (1 + root z) + 2 * z / r := by
    rw [mixing]
    unfold point at v
    rw [neg_div] at v
    linarith [show 2 * z / r = 2 * (z / r) by ring]
  refine (mul_le_mul_of_nonneg_right w (ratio_pos hz).le).trans_eq ?_
  field_simp
  linear_combination m * r * ratio_right z + 2 * ratio_left hz hu

theorem mixing_positive (hm : 0 < m) (hE : 0 < E) (hz : 0 < z) (hu : z < 1)
    (hr : 0 < r) (v : V r ≤ 0) : 0 < mixing m E z V r := by
  unfold mixing
  linarith [mul_pos hm (root_pos hz hu), div_pos hz hr]

theorem frame_tail (d : Regular P Q) (z : ℝ) :
    Tendsto (parallelPart z P Q) atTop (𝓝 0) ∧ Tendsto (tilt z P Q) atTop (𝓝 0) := by
  unfold parallelPart tilt
  constructor
  · simpa only [mul_zero, add_zero] using d.rightP.add (d.rightQ.const_mul (ratio z))
  · simpa only [mul_zero, sub_zero] using (d.rightP.const_mul (ratio z)).sub d.rightQ

end Zitter.BoundElectron
