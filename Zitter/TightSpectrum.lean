/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SexticCoefficients

/-!
# Rechecking the exact spread rule in the tighter ratio interval

The endpoints are the CODATA central ratio plus and minus one quoted
standard uncertainty. They are deterministic cutoffs here. The wider
example does not meet this test. Recheck both the lower bound and
attainability, with all enclosures stated as rational numbers.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Set
variable {v w : ℝ} {a b c d e f g M : ℤ}

private theorem narrow_fraction (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.7682781 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.7682873) :
    0.013450029915 ≤ 1 / (1 + v + w) ∧ 1 / (1 + v + w) ≤ 0.013450030193 := by
  have hp : 0 < v := by linarith
  have l : 14.379439422 ≤ v := (sq_le_sq₀ (by norm_num) hp.le).mp (by linarith only [hl])
  have u : v ≤ 14.379439743 := (sq_le_sq₀ hp.le (by norm_num)).mp (by linarith only [hu])
  have e := (koide_heaviest (by norm_num : (0 : ℝ) < 1) hv.le hw.le).mp (by simpa using hk)
  rw [one_pow, mul_one] at e
  have a : 28.21095722 ≤ √(3 * (1 + 4 * v + v ^ 2)) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    linarith only [l, hl]
  have b : √(3 * (1 + 4 * v + v ^ 2)) ≤ 28.210957781 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith only [u, hu]⟩
  have d : 0 < 1 + v + w := by linarith
  refine ⟨(le_div_iff₀ d).mpr ?_, (div_le_iff₀ d).mpr ?_⟩
  · linarith only [e, u, b]
  linarith only [e, l, a]

/-- The scale-free product lies strictly between two Farey neighbors
after multiplication by twelve. This requires both the mass-ratio window
and Koide's exact equality. No phase choice is used. -/
private theorem narrow_product (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.7682781 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.7682873) :
    825 / 33322 < 12 * (v * w) / (1 + v + w) ^ 3 ∧
      12 * (v * w) / (1 + v + w) ^ 3 < 433 / 17489 := by
  obtain ⟨l, u⟩ := narrow_fraction hv hw hk hl hu
  have d : 0 < 1 + v + w := by linarith
  let a := 1 / (1 + v + w)
  have e : 12 * (v * w) / (1 + v + w) ^ 3 = 2 * a - 12 * a ^ 2 + 12 * a ^ 3 := by
    unfold a
    field_simp
    linarith only [hk]
  rw [e]
  have p : 0 ≤ (0.013450029915 : ℝ) := by norm_num
  constructor
  · linarith only [l, pow_le_pow_left₀ (p.trans l) u 2, pow_le_pow_left₀ p l 3]
  linarith only [u, pow_le_pow_left₀ p l 2, pow_le_pow_left₀ (p.trans l) u 3]

/-- An explicit denominator certificate. The two positive integer gaps
add with weights 50811 and 33322 to exactly n. Reduction is unnecessary. -/
private theorem narrow_denominator {m n : ℤ} (hn : 0 < n)
    (hl : (825 : ℝ) / 33322 < (m : ℝ) / n) (hu : (m : ℝ) / n < 433 / 17489) :
    50811 ≤ n := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have a : 825 * n < 33322 * m := by
    have e : (825 : ℝ) * n < 33322 * m := by linarith only [(lt_div_iff₀ pn).mp hl]
    exact_mod_cast e
  have b : 17489 * m < 433 * n := by
    have e : (17489 : ℝ) * m < 433 * n := by linarith only [(div_lt_iff₀ pn).mp hu]
    exact_mod_cast e
  omega

private theorem narrow_left {w : ℝ}
    (h : w = 2 * (1 + 14.379439424) + √(3 * (1 + 4 * 14.379439424 + 14.379439424 ^ 2))) :
    0 ≤ 50811 * 12 * 14.379439424 * w - 1258 * (1 + 14.379439424 + w) ^ 3 := by
  have hl : 58.969836072 ≤ w := by
    rw [h, ← sub_le_iff_le_add']
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hu : w ≤ 58.969836073 := by
    rw [h, ← le_sub_iff_add_le']
    apply sqrt_le_iff.mpr
    norm_num
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 14.379439424 + w)
    (add_le_add_right hu (1 + 14.379439424)) 3
  linarith only [hl, he]

private theorem narrow_right {w : ℝ}
    (h : w = 2 * (1 + 14.37943974) + √(3 * (1 + 4 * 14.37943974 + 14.37943974 ^ 2))) :
    50811 * 12 * 14.37943974 * w - 1258 * (1 + 14.37943974 + w) ^ 3 ≤ 0 := by
  have hl : 58.969837255 ≤ w := by
    rw [h, ← sub_le_iff_le_add']
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hu : w ≤ 58.969837256 := by
    rw [h, ← le_sub_iff_add_le']
    apply sqrt_le_iff.mpr
    norm_num
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 14.37943974 + 58.969837255)
    (add_le_add_right hl (1 + 14.37943974)) 3
  linarith only [hu, he]

/-- Some physically ordered triple obeying both restrictions realizes
the mediant exactly. This witnesses sharpness for the given window. -/
private theorem narrow_exists :
    ∃ v w : ℝ, 1 < v ∧ v < w ∧ 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2 ∧
      206.7682781 ≤ v ^ 2 ∧ v ^ 2 ≤ 206.7682873 ∧
      12 * (v * w) / (1 + v + w) ^ 3 = 1258 / 50811 := by
  let W (x : ℝ) := 2 * (1 + x) + √(3 * (1 + 4 * x + x ^ 2))
  let F (x : ℝ) := 50811 * 12 * x * W x - 1258 * (1 + x + W x) ^ 3
  obtain ⟨v,⟨l, u⟩, e⟩ := intermediate_value_Icc'
    (show (14.379439424 : ℝ) ≤ 14.37943974 by norm_num)
    (show ContinuousOn F (Icc 14.379439424 14.37943974) by unfold F W; fun_prop)
    (show (0 : ℝ) ∈ Icc (F 14.37943974) (F 14.379439424) from
      ⟨narrow_right rfl, narrow_left rfl⟩)
  have hv : 1 < v := by linarith
  have hw : v < W v := by unfold W; linarith [sqrt_nonneg (3 * (1 + 4 * v + v ^ 2))]
  refine ⟨v,W v, hv, hw, ?_, ?_, ?_, ?_⟩
  · have h := (koide_heaviest (show (0 : ℝ) < 1 by norm_num) hv.le hw.le).mpr
      (by simp [W])
    simpa using h
  · linarith only [pow_le_pow_left₀ (by norm_num) l 2]
  · linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ v) u 2]
  apply (div_eq_iff (pow_ne_zero 3 (by linarith : 1 + v + W v ≠ 0))).mpr
  unfold F at e
  linarith only [e]

private theorem narrow_price {L N : ℤ} (hn : 0 < N)
    (l : (825 : ℝ) / 33322 < -(L : ℝ) / N) (u : -(L : ℝ) / N < 433 / 17489) :
    407746 ≤ 8 * N - L := by
  rw [← Int.cast_neg] at l u
  have n := narrow_denominator hn l u
  have h : 825 * N < 33322 * (-L) := by
    have p : (0 : ℝ) < N := by exact_mod_cast hn
    have e : (825 : ℝ) * N < 33322 * ((-L : ℤ) : ℝ) := by linarith only [(lt_div_iff₀ p).mp l]
    exact_mod_cast e
  omega

/-- Every such fit has an ordinary monomial coefficient of absolute value
at least 3343. Bounding one coefficient of an elementary-symmetric form
alone would not establish this result. -/
theorem tight_coefficient_bound (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.7682781 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.7682873)
    (hm : StrictShapeMin (familySextic a b c d e f g) 1 v w)
    (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M)
    (hf : |f| ≤ M) (hg : |g| ≤ M) : 3343 ≤ M := by
  obtain ⟨hn, eq⟩ := (family_vertex hv hw hk a b c d e f g).mp hm
  have h := narrow_product hv hw hk hl hu
  rw [eq] at h
  have hp := narrow_price hn h.1 h.2
  have h₁ := (abs_le.mp hb).1
  have h₂ := (abs_le.mp hc).1
  have h₃ := (abs_le.mp hd).2
  have h₄ := (abs_le.mp he).2
  have h₅ := (abs_le.mp hf).1
  have h₆ := (abs_le.mp hg).2
  omega

/-- The bound is attained. The coefficients here were chosen to realize
1258/50811. This tests the theorem, without claiming a physical law. -/
theorem tight_coefficient_attained :
    ∃ v w : ℝ, 1 < v ∧ v < w ∧ 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2 ∧
      206.7682781 ≤ v ^ 2 ∧ v ^ 2 ≤ 206.7682873 ∧
      StrictShapeMin (familySextic (-888) (-3342) (-3342) 3343 3342 (-3343) 3339) 1 v w ∧
      ¬ StrictShapeMin (familySextic 0 0 0 0 0 0 1) 1 v w := by
  obtain ⟨v, w, hv, hw, hk, l, u, h⟩ := narrow_exists
  refine ⟨v, w, hv, hw, hk, l, u, ?_, ?_⟩
  · apply (family_vertex hv hw hk _ _ _ _ _ _ _).mpr
    rw [h]
    norm_num
  intro hm
  have bad := (family_vertex hv hw hk _ _ _ _ _ _ _).mp hm
  rw [h] at bad
  norm_num at bad

end Zitter.Spectroscopy
