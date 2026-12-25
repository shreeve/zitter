/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNode
import Zitter.BoundStability

/-!
# A weighted estimate for the spinor along the reference direction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {u a m z r R A : ℝ} {f y B : ℝ → ℝ}

theorem flux_identity (hr : 0 < r) (hn : r ≠ R) (h : A * R = u) :
    -A * R / (r - R) ^ 2 + 2 * multiplier A R r * (u / r - 2 * A) =
      -3 * A ^ 2 - multiplier A R r ^ 2 - u * (1 - u) / (r - R) ^ 2 := by
  rw [← h, multiplier]
  have := sub_ne_zero.mpr hn
  field_simp
  ring

theorem flux_decay (hr : 0 < r) (hn : r ≠ R) (h : m * a / 2 * R = u)
    (hm : 0 < m) (hu : 1 / 2 < u) (e : a ^ 2 + u ^ 2 = 1) :
    let A := m * a / 2
    (-A) * R / (r - R) ^ 2 + 2 * multiplier A R r * (u / r - m * a) ≤
      -3 * A ^ 2 - (1 + 4 / 3 * (1 / (m * r)) ^ 2) * multiplier A R r ^ 2 := by
  have g := flux_identity hr hn h
  rw [show 2 * (m * a / 2) = m * a by ring] at g
  dsimp only
  rw [g]
  have j : a ^ 2 / 3 ≤ u * (1 - u) := by
    have ul : u ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ul) (sub_nonneg.mpr hu.le)]
  have k : 4 / 3 * (1 / (m * r)) ^ 2 * multiplier (m * a / 2) R r ^ 2 =
      (a ^ 2 / 3) / (r - R) ^ 2 := by
    unfold multiplier
    have := sub_ne_zero.mpr hn
    field_simp
    ring
  linarith only [k, div_le_div_of_nonneg_right j (sq_nonneg (r - R))]

/-- General comparison at every radius except the selected node. -/
theorem flux_estimate {G : ℝ} (hr : 0 < r) (hn : r ≠ R) (h : m * a / 2 * R = u)
    (hm : 0 < m) (hu : 1 / 2 < u)
    (e : a ^ 2 + u ^ 2 = 1)
    (q : ∀ X : ℝ, -(1 + 4 / 3 * (1 / (m * r)) ^ 2) * X ^ 2 -
      2 * B r * X * y r + 3 * (m * a / 2) ^ 2 * y r ^ 2 ≤ G)
    (df : HasDerivAt f ((u / r - m * a) * f r - B r * y r) r) :
    ∃ t, HasDerivAt (fun x => multiplier (m * a / 2) R x * f x ^ 2) t r ∧
      t ≤ G -
        3 * (m * a / 2) ^ 2 * (f r ^ 2 + y r ^ 2) := by
  refine ⟨_, (multiplier_deriv _ hn).mul (df.pow 2), ?_⟩
  have j := q (multiplier (m * a / 2) R r * f r)
  have s := mul_le_mul_of_nonneg_right (flux_decay hr hn h hm hu e) (sq_nonneg (f r))
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith only [s, j]

/-- Weighted comparison at every radius except the selected node. -/
theorem flux_comparison (hr : 0 < r) (hn : r ≠ R) (h : m * a / 2 * R = u)
    (hm : 0 < m) (hu : 1 / 2 < u) (ha : 0 < a)
    (e : a ^ 2 + u ^ 2 = 1) (hz : 4 * z ^ 2 < 3)
    (lo : 0 ≤ B r) (hi : B r ≤ m * (2 * u + (a + z) * (1 / (m * r))))
    (df : HasDerivAt f ((u / r - m * a) * f r - B r * y r) r) :
    ∃ t, HasDerivAt (fun x => multiplier (m * a / 2) R x * f x ^ 2) t r ∧
      t ≤ 4 * m ^ 2 * ((1 + u / (m * a) * r⁻¹) * y r ^ 2) -
        3 * (m * a / 2) ^ 2 * (f r ^ 2 + y r ^ 2) := by
  apply flux_estimate hr hn h hm hu e _ df
  intro X
  have j := uniform_square hu ha e hz (by positivity) lo hi
    X (y r)
  rw [show u / a * (1 / (m * r)) = u / (m * a) * r⁻¹ by
    simp only [div_eq_mul_inv, mul_inv]; ring] at j
  linarith only [j]

end Zitter.BoundElectron
