/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ShapeMinimum

/-!
# The vertex condition when the spread is measured separately

Keep the measured sum and pair sum fixed, dropping the exact Koide
equality. The coefficient multiplying the spread error matters even
when that error is small.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {v w : ℝ}

/-- Generalized vertex condition. Here δ is the departure from the
Koide circle and X is twelve times the scale-free product. -/
theorem family_vertex_general (hv : 1 < v) (hw : v < w)
    (a b c d e f g : ℤ) :
    let L := 24 * a + b - 8 * c + 3 * d - 3 * e + f
    let B := -12 * a + 7 * b + 4 * c - 3 * d - 3 * e + f
    let N := 3 * a - 3 * b - 3 * c + 3 * d + 3 * e - 3 * f + g
    let δ := 6 * (v + v * w + w) / (1 + v + w) ^ 2 - 1
    let X := 12 * (v * w) / (1 + v + w) ^ 3
    StrictShapeMin (familySextic a b c d e f g) 1 v w ↔
      0 < N ∧ (L : ℝ) + B * δ + N * X = 0 := by
  let L := 24 * a + b - 8 * c + 3 * d - 3 * e + f
  let B := -12 * a + 7 * b + 4 * c - 3 * d - 3 * e + f
  let N := 3 * a - 3 * b - 3 * c + 3 * d + 3 * e - 3 * f + g
  let S := 1 + v + w
  let P := v + v * w + w
  have hs : 0 < S := by unfold S; linarith
  let K : ℝ := 216 * (a * (S ^ 6 - 6 * S ^ 4 * P + 9 * S ^ 2 * P ^ 2 - 2 * P ^ 3) +
    b * (S ^ 4 * P - 4 * S ^ 2 * P ^ 2 + 2 * P ^ 3) + c * (S ^ 2 * P ^ 2 - 2 * P ^ 3) + e * P ^ 3)
  have h (u t z : ℝ) (l : u + t + z = 1 + v + w)
      (r : u * t + t * z + z * u = 1 * v + v * w + w * 1) :
      216 * familySextic a b c d e f g u t z =
        K + 36 * (((L : ℝ) - B) * S ^ 3 + 6 * (B : ℝ) * S * P) * (u * t * z) +
          216 * (N : ℝ) * (u * t * z) ^ 2 := by
    have r' : u * t + t * z + z * u = P := by simpa [P] using r
    change u + t + z = S at l
    rw [family_elementary, l, r']
    unfold K L B N
    push_cast
    ring
  rw [shape_minimum_iff hv hw h]
  have pos : 0 < 216 * (N : ℝ) ↔ 0 < N := by
    rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 216), Int.cast_pos]
  rw [pos]
  refine and_congr_right fun _ => ?_
  change 36 * (((L : ℝ) - B) * S ^ 3 + 6 * (B : ℝ) * S * P) +
    2 * (216 * (N : ℝ)) * (1 * v * w) = 0 ↔
    (L : ℝ) + B * (6 * P / S ^ 2 - 1) + N * (12 * (v * w) / S ^ 3) = 0
  field_simp
  constructor <;> intro e' <;> linarith only [e']

end Zitter.Spectroscopy
