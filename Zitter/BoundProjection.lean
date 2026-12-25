/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOverlap
import Zitter.BoundFlux

/-!
# Projecting the radial Dirac system onto the reference direction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Parallel component of the difference from the comparison wave.
Both rotated components include the common factor sqrt(1+k^2). -/
def along (m a : ℝ) (P Q : ℝ → ℝ) (c r : ℝ) :=
  P r + ratio a * Q r - (1 + ratio a ^ 2) * c * ground m a r

/-- The electric field only appears in the mixing coefficient. -/
def mixing (m E a : ℝ) (V : ℝ → ℝ) (r : ℝ) :=
  m * root a + E - V r + a / r

variable {m E a z c r : ℝ} {V P Q : ℝ → ℝ}

theorem frame_norm (m a c r : ℝ) (P Q : ℝ → ℝ) :
    along m a P Q c r ^ 2 + across a P Q r ^ 2 = (1 + ratio a ^ 2) *
      discrepancy P Q (ground m a) (small m a) c r := by
  unfold along across discrepancy small
  ring

theorem Radial.along_deriv (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    (c : ℝ) (hr : 0 < r) :
    HasDerivAt (along m a P Q c)
      ((root a / r - m * a) * along m a P Q c r - mixing m E a V r * across a P Q r) r := by
  refine (((h.upper r hr).add ((h.lower r hr).const_mul (ratio a))).sub
    ((ground_deriv m a hr).const_mul ((1 + ratio a ^ 2) * c))).congr_deriv ?_
  unfold along mixing across
  field_simp
  linear_combination (m * r * Q r - P r) * ratio_left ha hu -
    (m * r * P r + Q r) * ratio_right a

theorem along_limits (d : Regular P Q) (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (c : ℝ) :
    Tendsto (along m a P Q c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (along m a P Q c) atTop (𝓝 0) := by
  have g := ground_regular hm ha hu
  unfold along
  constructor
  · simpa only [mul_zero, add_zero, sub_zero] using
      (d.leftP.add (d.leftQ.const_mul (ratio a))).sub
        (g.leftP.const_mul ((1 + ratio a ^ 2) * c))
  · simpa only [mul_zero, add_zero, sub_zero] using
      (d.rightP.add (d.rightQ.const_mul (ratio a))).sub
        (g.rightP.const_mul ((1 + ratio a ^ 2) * c))

theorem mixing_bound (hm : 0 < m) (hE : 0 < E) (he : E ≤ m * root a)
    (ha : 0 < a) (hr : 0 < r) (v : point z r ≤ V r ∧ V r ≤ 0) :
    0 ≤ mixing m E a V r ∧
      mixing m E a V r ≤ m * (2 * root a + (a + z) * (1 / (m * r))) := by
  have e : m * (2 * root a + (a + z) * (1 / (m * r))) =
      2 * m * root a + a / r - point z r := by unfold point; field_simp; ring
  rw [e, mixing]
  constructor <;> linarith [div_pos ha hr, v.1, v.2]

/-- A scale exists that kills the pole in the comparison estimate. -/
theorem align_at (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (P Q : ℝ → ℝ) :
    ∃ R c, 0 < R ∧ m * a / 2 * R = root a ∧ along m a P Q c R = 0 := by
  let R := root a / (m * a / 2)
  have hr : 0 < R := by have := root_pos ha hu; unfold R; positivity
  have hp := ground_pos m a hr
  refine ⟨R, (P R + ratio a * Q R) / ((1 + ratio a ^ 2) * ground m a R),
    hr, mul_div_cancel₀ _ (by positivity), ?_⟩
  unfold along
  field_simp
  ring

end Zitter.BoundElectron
