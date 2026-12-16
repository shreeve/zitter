/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GeometricCharge
import Zitter.SpinGap
import Zitter.SpinNeutral

/-!
# Quantitative consequences of geometric charge

Use the canonical Einstein and Maxwell kinetic terms on an
unwarped product, α from q² = 4πα, and the broad input interval
for the ratio of Planck to electron mass.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {G m d α q b R ℓ : ℝ}

/-- Charge, curvature and the invariant scalar gap share a single
budget. B denotes the normalized mean squared Killing length. -/
theorem geometric_gap {B : ℝ} (hg : 0 < G)
    (hn : B = 16 * π * G) (hq : q ^ 2 = 4 * π * α)
    (hc : q ^ 2 * b ^ 2 ≤ B * (d ^ 2 - R / 8 - 3 / 8 * ℓ * (1 - b ^ 2))) :
    R / 8 + α / (4 * G) * b ^ 2 + 3 / 8 * ℓ * (1 - b ^ 2) ≤ d ^ 2 := by
  rw [hn, hq] at hc
  apply le_of_mul_le_mul_left _ (show 0 < 16 * π * G by positivity)
  field_simp
  exact le_of_mul_le_mul_left (by linarith only [hc]) (by positivity : 0 < π)

/-- The stronger of two lower bounds need not hold, but their
minimum always does. No sign assumption on curvature is needed. -/
theorem gap_minimum (hb : b ^ 2 ≤ 1)
    (h : R / 8 + α / (4 * G) * b ^ 2 + 3 / 8 * ℓ * (1 - b ^ 2) ≤ d ^ 2) :
    R / 8 + min (α / (4 * G)) (3 / 8 * ℓ) ≤ d ^ 2 := by
  rcases le_total (α / (4 * G)) (3 / 8 * ℓ) with e | e
  · rw [min_eq_left e]
    linarith only [h, mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hb)]
  · rw [min_eq_right e]
    linarith only [h, mul_le_mul_of_nonneg_right e (sq_nonneg b)]

/-- For a charged lepton in the electron interval and nonnegative
weighted scalar curvature, the amplitude must be highly concentrated. -/
theorem electron_overlap {L : ℝ} (hg : G * L = 1) (hl : 0 < L)
    (ha : 1 / 138 ≤ α) (hs : 560 * 10 ^ 42 ≤ L / m ^ 2)
    (hb : b ^ 2 ≤ 1) (hr : 0 ≤ R) (hp : 0 ≤ ℓ) (hm : d ^ 2 ≤ m ^ 2)
    (h : R / 8 + α / (4 * G) * b ^ 2 + 3 / 8 * ℓ * (1 - b ^ 2) ≤ d ^ 2) :
    b ^ 2 < 1 / 10 ^ 42 := by
  have hG := pos_of_mul_pos_left (by linarith : 0 < G * L) hl.le
  apply geometric_fraction hg hl ha hs
  have h1 : α / (4 * G) * b ^ 2 ≤ m ^ 2 := by
    linarith [mul_nonneg hp (sub_nonneg.mpr hb)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  linarith

/-- For the same electron interval, the longest Killing vector
must exceed the root mean square by more than 10²¹. C bounds
its squared length, normalized by the mean square. -/
theorem electron_orbit {C L : ℝ} (hg : G * L = 1) (hl : 0 < L)
    (ha : 1 / 138 ≤ α) (hs : 560 * 10 ^ 42 ≤ L / m ^ 2)
    (hq : q ^ 2 = 4 * π * α) (hr : 0 ≤ R) (hc : 0 ≤ C) (hm : d ^ 2 ≤ m ^ 2)
    (h : q ^ 2 ≤ C * (16 * π * G) * (d ^ 2 - R / 8)) : 10 ^ 42 < C := by
  have hG := pos_of_mul_pos_left (by linarith : 0 < G * L) hl.le
  have hh : α ≤ C * 4 * G * m ^ 2 := by
    rw [hq] at h
    apply le_of_mul_le_mul_left _ (show 0 < 4 * π by positivity)
    linarith [mul_le_mul_of_nonneg_left (show d ^ 2 - R / 8 ≤ m ^ 2 by linarith)
      (show 0 ≤ C * (16 * π * G) by positivity)]
  by_contra! hC
  have he := geometric_fraction hg hl ha hs (f := 1 / 10 ^ 21) (by
    linarith [mul_le_mul_of_nonneg_right hC (mul_nonneg hG.le (sq_nonneg m))])
  norm_num at he

/-- The neutral gap lies essentially below the electron mass
squared, with a further improvement for each fixed dimension. -/
theorem electron_neutral {n : ℝ} (hn : 1 ≤ n)
    (hs : b ^ 2 < 1 / 10 ^ 42) (hr : 0 ≤ R) (hp : 0 ≤ ℓ) (hm : d ^ 2 ≤ m ^ 2)
    (h : n ^ 2 * ℓ * (1 - b ^ 2) ≤ (n - 1) ^ 2 * d ^ 2 - n * (n - 1) * R / 4) :
    ℓ * (1 - 1 / 10 ^ 42) ≤ ((n - 1) / n) ^ 2 * m ^ 2 := by
  have hn' : 0 < n := by linarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_left hs.le (mul_nonneg (sq_nonneg n) hp),
    mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hn)) hr,
    mul_le_mul_of_nonneg_left hm (sq_nonneg (n - 1))]

end Zitter.MassScale
