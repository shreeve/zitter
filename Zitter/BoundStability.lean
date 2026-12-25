/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSharp

/-!
# Uniform constants for comparison with the matched Coulomb spinor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {u a z x m B : ℝ}

/-- A dimensionless estimate for the off-diagonal coefficient of the
rotated radial equation. x = 1/(mr). The discarded terms are nonnegative
throughout the subcritical interval. -/
theorem coupling_bound (hu : 1 / 2 < u) (ha : 0 < a) (e : a ^ 2 + u ^ 2 = 1)
    (hz : 4 * z ^ 2 < 3) (hx : 0 ≤ x) :
    (2 * u + (a + z) * x) ^ 2 + 3 / 4 * a ^ 2 * (1 + 4 / 3 * x ^ 2) ≤
      4 * (1 + u / a * x) * (1 + 4 / 3 * x ^ 2) := by
  have hp : 0 < u := by linarith
  have au : a ^ 2 ≤ 3 / 4 := by nlinarith
  have ul : u ≤ 1 := by nlinarith
  have za : a * z ≤ 3 / 4 := by nlinarith [sq_nonneg (a - z)]
  have j : a + z - 1 / a ≤ 2 / 3 * a := by
    rw [sub_le_comm, le_div_iff₀ ha]
    nlinarith
  have k : (a + z) ^ 2 + a ^ 2 ≤ 4 := by nlinarith
  have j' : 4 * u * (a + z - 1 / a) * x ≤ 8 / 3 * a * x := by
    have g := mul_le_mul_of_nonneg_left j hp.le
    nlinarith only [mul_le_mul_of_nonneg_right g hx, mul_le_mul_of_nonneg_right ul
      (show 0 ≤ a * x by positivity)]
  have t : (8 / 3 : ℝ) * a * x ≤ 2 * a ^ 2 + x ^ 2 := by
    nlinarith [sq_nonneg (4 / 3 * a - x)]
  simp only [div_eq_mul_inv] at j' ⊢
  linarith only [e, j', t, mul_le_mul_of_nonneg_right k (sq_nonneg x), sq_nonneg x,
    sq_nonneg a, show 0 ≤ u * a⁻¹ * x ^ 3 by positivity]

/-- Complete the square in the comparison flux. No derivative or electric
field bound beyond the two inequalities on B is used in this step. -/
theorem uniform_square (hu : 1 / 2 < u) (ha : 0 < a)
    (e : a ^ 2 + u ^ 2 = 1) (hz : 4 * z ^ 2 < 3) (hx : 0 ≤ x)
    (hB : 0 ≤ B) (hB' : B ≤ m * (2 * u + (a + z) * x)) (X Y : ℝ) :
    -(1 + 4 / 3 * x ^ 2) * X ^ 2 - 2 * B * X * Y + 3 * (m * a / 2) ^ 2 * Y ^ 2 ≤
      4 * m ^ 2 * (1 + u / a * x) * Y ^ 2 := by
  have k := pow_le_pow_left₀ hB hB' 2
  have w := mul_le_mul_of_nonneg_left (coupling_bound hu ha e hz hx) (sq_nonneg m)
  have s : B ^ 2 + 3 * (m * a / 2) ^ 2 * (1 + 4 / 3 * x ^ 2) ≤
      4 * m ^ 2 * (1 + u / a * x) * (1 + 4 / 3 * x ^ 2) := by linarith only [k, w]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 4 / 3 * x ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg Y),
    sq_nonneg ((1 + 4 / 3 * x ^ 2) * X + B * Y)]

end Zitter.BoundElectron
