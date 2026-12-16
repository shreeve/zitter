/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonRuler

/-!
# What an empirical mass relation would require of a shape coefficient

Set the first square root of mass to 1, with the other two v and w.
Assume Koide's coefficient is exactly 2/3, and the muon to electron
mass ratio is in the stated window. The rational bounds are proved by
ordered field arithmetic. No decimal value of the electron mass is used.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {v w : ℝ}

private theorem root_fraction (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.76825 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.76831) :
    0.01345002921 ≤ 1 / (1 + v + w) ∧ 1 / (1 + v + w) ≤ 0.01345003105 := by
  have hp : 0 < v := by linarith
  have l : 14.37943844 ≤ v := (sq_le_sq₀ (by norm_num) hp.le).mp (by linarith only [hl])
  have u : v ≤ 14.37944054 := (sq_le_sq₀ hp.le (by norm_num)).mp (by linarith only [hu])
  have e := (koide_heaviest (by norm_num : (0 : ℝ) < 1) hv.le hw.le).mp (by simpa using hk)
  rw [one_pow, mul_one] at e
  have a : 28.21095550 ≤ √(3 * (1 + 4 * v + v ^ 2)) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    linarith only [l, hl]
  have b : √(3 * (1 + 4 * v + v ^ 2)) ≤ 28.21095918 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith only [u, hu]⟩
  have d : 0 < 1 + v + w := by linarith
  refine ⟨(le_div_iff₀ d).mpr ?_, (div_le_iff₀ d).mpr ?_⟩
  · linarith only [e, u, b]
  linarith only [e, l, a]

/-- The scale-free product lies strictly between two Farey neighbors
after multiplication by twelve. This requires both the mass-ratio window
and Koide's exact equality. No phase choice is used. -/
theorem koide_product (hv : 1 < v) (hw : v < w)
    (hk : 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2)
    (hl : 206.76825 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.76831) :
    392 / 15833 < 12 * (v * w) / (1 + v + w) ^ 3 ∧ 12 * (v * w) / (1 + v + w) ^ 3 < 41 / 1656 := by
  obtain ⟨l, u⟩ := root_fraction hv hw hk hl hu
  have d : 0 < 1 + v + w := by linarith
  let a := 1 / (1 + v + w)
  have e : 12 * (v * w) / (1 + v + w) ^ 3 = 2 * a - 12 * a ^ 2 + 12 * a ^ 3 := by
    unfold a
    field_simp
    linarith only [hk]
  rw [e]
  have p : 0 ≤ (0.01345002921 : ℝ) := by norm_num
  constructor
  · linarith only [l, pow_le_pow_left₀ (p.trans l) u 2, pow_le_pow_left₀ p l 3]
  linarith only [u, pow_le_pow_left₀ p l 2, pow_le_pow_left₀ (p.trans l) u 3]

/-- An explicit denominator certificate. The two positive integer gaps
add with weights 1656 and 15833 to exactly n. Reduction is unnecessary. -/
theorem product_denominator {m n : ℤ} (hn : 0 < n)
    (hl : (392 : ℝ) / 15833 < (m : ℝ) / n) (hu : (m : ℝ) / n < 41 / 1656) :
    17489 ≤ n := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have a : 392 * n < 15833 * m := by
    have e : (392 : ℝ) * n < 15833 * m := by linarith only [(lt_div_iff₀ pn).mp hl]
    exact_mod_cast e
  have b : 1656 * m < 41 * n := by
    have e : (1656 : ℝ) * m < 41 * n := by linarith only [(div_lt_iff₀ pn).mp hu]
    exact_mod_cast e
  omega

/-- The denominator certificate for the open rational interval is sharp.
This only checks interval membership. -/
theorem product_mediant :
    (392 : ℝ) / 15833 < 433 / 17489 ∧ (433 : ℝ) / 17489 < 41 / 1656 := by
  norm_num

end Zitter.Spectroscopy
