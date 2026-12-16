/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ShapeMinimum

/-!
# A sharp integer-coefficient test with specified empirical inputs

For permutation-invariant homogeneous sextics on the Koide circle
in ordinary monomial coordinates, determine the smallest possible
maximum absolute integer coefficient. The interval is a comparison
window around the measured ratio. It has no probabilistic meaning.
The minimizing example is deliberately constructed from that window.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {v w : ℝ} {a b c d e f g M : ℤ}

/-- The coefficient test for a strict local minimum at an ordered
spectrum 1, v, w. Scale, sum and Koide's relation are fixed. -/
theorem family_vertex (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2) (a b c d e f g : ℤ) :
    let L := 24 * a + b - 8 * c + 3 * d - 3 * e + f
    let N := 3 * a - 3 * b - 3 * c + 3 * d + 3 * e - 3 * f + g
    StrictShapeMin (familySextic a b c d e f g) 1 v w ↔
      0 < N ∧ 12 * (v * w) / (1 + v + w) ^ 3 = -(L : ℝ) / N := by
  let L := 24 * a + b - 8 * c + 3 * d - 3 * e + f
  let N := 3 * a - 3 * b - 3 * c + 3 * d + 3 * e - 3 * f + g
  let S := 1 + v + w
  have hs : 0 < S := by unfold S; linarith
  have hp : 6 * (1 * v + v * w + w * 1) = S ^ 2 := by unfold S; linarith
  have h (u t z : ℝ) (l : u + t + z = 1 + v + w)
      (r : u * t + t * z + z * u = 1 * v + v * w + w * 1) :=
    family_quadratic a b c d e f g u t z S l (by rw [r, hp])
  rw [shape_minimum_iff hv hw h]
  change (0 < 216 * (N : ℝ) ∧ 36 * (L : ℝ) * S ^ 3 + 2 * (216 * (N : ℝ)) * (1 * v * w) = 0) ↔
    0 < N ∧ 12 * (v * w) / S ^ 3 = -(L : ℝ) / N
  have pos : 0 < 216 * (N : ℝ) ↔ 0 < N := by
    rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 216), Int.cast_pos]
  rw [pos]
  refine and_congr_right fun hn => ?_
  have n : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [div_eq_div_iff (by positivity : S ^ 3 ≠ 0) n.ne']
  constructor <;> intro eq <;> linarith only [eq]

private theorem price {L N : ℤ} (hn : 0 < N)
    (l : (392 : ℝ) / 15833 < -(L : ℝ) / N) (u : -(L : ℝ) / N < 41 / 1656) :
    140345 ≤ 8 * N - L := by
  rw [← Int.cast_neg] at l u
  have n := product_denominator hn l u
  have h : 392 * N < 15833 * (-L) := by
    have p : (0 : ℝ) < N := by exact_mod_cast hn
    have e : (392 : ℝ) * N < 15833 * ((-L : ℤ) : ℝ) := by linarith only [(lt_div_iff₀ p).mp l]
    exact_mod_cast e
  omega

/-- Every such fit has an ordinary monomial coefficient of absolute value
at least 1151. Bounding one coefficient of an elementary-symmetric form
alone would not establish this result. -/
theorem sextic_coefficient_bound (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.76825 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.76831)
    (hm : StrictShapeMin (familySextic a b c d e f g) 1 v w)
    (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M)
    (hf : |f| ≤ M) (hg : |g| ≤ M) : 1151 ≤ M := by
  obtain ⟨hn, eq⟩ := (family_vertex hv hw hk a b c d e f g).mp hm
  have h := koide_product hv hw hk hl hu
  rw [eq] at h
  have hp := price hn h.1 h.2
  have h₁ := (abs_le.mp hb).1
  have h₂ := (abs_le.mp hc).1
  have h₃ := (abs_le.mp hd).2
  have h₄ := (abs_le.mp he).2
  have h₅ := (abs_le.mp hf).1
  have h₆ := (abs_le.mp hg).2
  omega

/-- The bound is attained. The coefficients here were chosen to realize
433/17489. This tests the theorem, without claiming a physical law. -/
theorem sextic_coefficient_attained :
    ∃ v w : ℝ, 1 < v ∧ v < w ∧ 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2 ∧
      206.76825 ≤ v ^ 2 ∧ v ^ 2 ≤ 206.76831 ∧
      StrictShapeMin (familySextic (-305) (-1151) (-1149) 1150 1151 (-1151) 1148) 1 v w ∧
      ¬ StrictShapeMin (familySextic 0 0 0 0 0 0 1) 1 v w := by
  obtain ⟨v, w, hv, hw, hk, l, u, h⟩ := koide_mediant_exists
  refine ⟨v, w, hv, hw, hk, l, u, ?_, ?_⟩
  · apply (family_vertex hv hw hk _ _ _ _ _ _ _).mpr
    rw [h]
    norm_num
  intro hm
  have bad := (family_vertex hv hw hk _ _ _ _ _ _ _).mp hm
  rw [h] at bad
  norm_num at bad

end Zitter.Spectroscopy
