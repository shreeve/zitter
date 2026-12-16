/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpreadWindow

/-!
# A lower bound with no exact Koide equality

Bounding the seven integer coefficients gives short intervals for three
combinations L, B, N. Only one pair L, N survives the initial bounds,
and the sign of B excludes it.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {v w : ℝ} {a b c d e f g : ℤ}

private theorem coefficient_obstruction {L B N : ℤ} {δ X : ℝ}
    (n : 0 < N) (n₁ : 8 * N - L ≤ 1586) (b₁ : -390 ≤ 2 * B + L) (b₂ : 2 * B + L ≤ 390)
    (c : 3 * B + L + 4 * N ≤ 468)
    (l : -0.000011 ≤ δ) (h : δ ≤ 0.000024)
    (u : 0.024756 ≤ X) (z : X ≤ 0.024762)
    (e : (L : ℝ) + B * δ + N * X = 0) : False := by
  have pn : (0 : ℝ) < N := by exact_mod_cast n
  have H₁ := mul_le_mul_of_nonneg_left u pn.le
  have H₂ := mul_le_mul_of_nonneg_left z pn.le
  have d : |δ| ≤ 0.000024 := abs_le.mpr ⟨by linarith, h⟩
  have A : (-390 : ℝ) ≤ 2 * B + L := by exact_mod_cast b₁
  have D : 2 * (B : ℝ) + L ≤ 390 := by exact_mod_cast b₂
  have K : 8 * (N : ℝ) - L ≤ 1586 := by exact_mod_cast n₁
  have U : |(B : ℝ)| ≤ 198 := by
    rcases le_total 0 (B : ℝ) with p | p
    · rw [abs_of_nonneg p]
      linarith only [mul_le_mul_of_nonneg_left h p,D,K,H₂, e]
    rw [abs_of_nonpos p]
    linarith only [mul_le_mul_of_nonpos_left h p,A,H₁, e, pn]
  have P := abs_le.mp (show |(B : ℝ) * δ| ≤ 198 * 0.000024 by
    rw [abs_mul]
    exact mul_le_mul U d (abs_nonneg _) (by norm_num))
  have j₁ : -4752 + 24756 * N ≤ -1000000 * L := by
    have t : (-4752 : ℝ) + 24756 * N ≤ -1000000 * L := by linarith only [e,P.1,H₁]
    exact_mod_cast t
  have j₂ : -1000000 * L ≤ 4752 + 24762 * N := by
    have t : (-1000000 : ℝ) * L ≤ 4752 + 24762 * N := by linarith only [e,P.2,H₂]
    exact_mod_cast t
  have lt : -5 ≤ L ∧ L ≤ 0 := by omega
  have pair : L = -3 ∧ N = 121 := by
    obtain ⟨l₁, l₂⟩ := lt
    interval_cases L <;> omega
  have nb : (B : ℝ) ≤ 0 := by exact_mod_cast (show B ≤ 0 by omega)
  obtain ⟨rfl, rfl⟩ := pair
  norm_num at e
  linarith only [e, z,(abs_le.mp U).1, mul_le_mul_of_nonpos_left l nb]

/-- With two independently bracketed ratios, a degree-six homogeneous
symmetric fit still requires some coefficient with magnitude at least
14. No exact value of the spread is imposed. -/
theorem relaxed_coefficient_bound (hv : 1 < v) (hl : 206.76825 ≤ v ^ 2)
    (hu : v ^ 2 ≤ 206.76831) (hl' : 58.9676 ≤ w) (hu' : w ≤ 58.9708)
    (hm : StrictShapeMin (familySextic a b c d e f g) 1 v w)
    {M : ℤ} (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (he : |e| ≤ M) (hf : |f| ≤ M) (hg : |g| ≤ M) : 14 ≤ M := by
  by_contra! ht
  have hw : v < w := by nlinarith
  obtain ⟨n, r⟩ := (family_vertex_general hv hw a b c d e f g).mp hm
  obtain ⟨l, h, u, z⟩ := spread_window hv hl hu hl' hu'
  obtain ⟨b₁, b₂⟩ := abs_le.mp hb
  obtain ⟨c₁, c₂⟩ := abs_le.mp hc
  obtain ⟨d₁, d₂⟩ := abs_le.mp hd
  obtain ⟨e₁, e₂⟩ := abs_le.mp he
  obtain ⟨f₁, f₂⟩ := abs_le.mp hf
  obtain ⟨g₁, g₂⟩ := abs_le.mp hg
  exact coefficient_obstruction n (by omega) (by omega) (by omega) (by omega) l h u z r

end Zitter.Spectroscopy
