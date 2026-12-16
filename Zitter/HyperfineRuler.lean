/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpectralRuler

/-!
# The first hyperfine correction and its inverse

Take the leading triplet 1S to 2S formula and the hyperfine splitting
through relative order α. In these inputs a = α, k = 12(8/9 + log(2)/2)/(7π)
and x = 9g/(28f). Work with any k > 0 to isolate the weak-coupling
hypothesis. These approximations are inputs from bound-state QED.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real
variable {k x y f g F a b : ℝ}

/-- The hyperfine to optical ratio increases up to the turn of the cubic. -/
theorem hyperfine_increasing (hk : 0 < k) (hx : 0 ≤ x) (h : x < y) (hy : 3 * k * y ≤ 2) :
    x ^ 2 * (1 - k * x) < y ^ 2 * (1 - k * y) := by
  have h₁ : 0 < (y - x) * (2 * x + y) := mul_pos (sub_pos.mpr h) (by linarith)
  have h₂ := mul_pos hk h₁
  have h₃ := mul_le_mul_of_nonneg_right hy (show 0 ≤ x + y by linarith)
  have h₄ : 0 < (x + y) - k * (x ^ 2 + x * y + y ^ 2) := by linarith only [h₂, h₃]
  linarith only [mul_pos (sub_pos.mpr h) h₄]

/-- Every positive scaled ratio up to 4/(27k²) has exactly one solution
on the increasing branch, including the turning point. -/
theorem hyperfine_inverse (hk : 0 < k) (hx : 0 < x) (hu : x ≤ 4 / (27 * k ^ 2)) :
    ∃! a : ℝ, 0 < a ∧ 3 * k * a ≤ 2 ∧ a ^ 2 * (1 - k * a) = x := by
  let t := 2 / (3 * k)
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ 2 * (1 - k * t) = 4 / (27 * k ^ 2) := by unfold t; field_simp; ring
  obtain ⟨a, ⟨ha, hb⟩, e⟩ := intermediate_value_Icc ht.le
    (show ContinuousOn (fun u : ℝ => u ^ 2 * (1 - k * u)) (Set.Icc 0 t) by fun_prop)
    (show x ∈ Set.Icc (0 ^ 2 * (1 - k * 0)) (t ^ 2 * (1 - k * t)) from
      ⟨by simpa using hx.le, he.symm ▸ hu⟩)
  have ha' : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp at e; linarith)
  have ht' : 3 * k * a ≤ 2 := (le_div_iff₀' (by positivity : 0 < 3 * k)).mp hb
  refine ⟨a, ⟨ha', ht', e⟩, ?_⟩
  rintro b ⟨hb', ht'', e'⟩
  rcases lt_trichotomy b a with h | h | h
  · exact ((hyperfine_increasing hk hb'.le h ht').ne (e'.trans e.symm)).elim
  · exact h
  exact ((hyperfine_increasing hk ha h ht'').ne (e.trans e'.symm)).elim

/-- Exact algebra for the first relative correction. The weak branch is
needed for uniqueness of the inferred a, not for the identity. -/
theorem hyperfine_ruler (hF : 0 < F) (ha : 0 < a)
    (hf : f = 3 / 16 * F * a ^ 2) (hg : g = 7 / 12 * F * a ^ 4 * (1 - k * a)) (c : ℝ) :
    a ^ 2 * (1 - k * a) = 9 * g / (28 * f) ∧
    c / (4 * π * F) = 3 * c * a ^ 2 / (64 * π * f) := by
  subst f g
  have hp := pi_pos
  constructor <;> field_simp <;> ring

/-- Extending the cubic beyond its domain of perturbative use introduces
a second positive root. Both give positive hyperfine factors. -/
theorem hyperfine_two_roots (hk : 0 < k) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 3 * k * a < 2 ∧ 2 < 3 * k * b ∧ k * b < 1 ∧
      a ^ 2 * (1 - k * a) = b ^ 2 * (1 - k * b) := by
  refine ⟨3 / (7 * k), 6 / (7 * k), by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp <;> norm_num

end Zitter.Spectroscopy
