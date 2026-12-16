/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# What a low-degree symmetric polynomial can distinguish

On a triple with fixed sum s and pair sum p a symmetric polynomial
of degree at most five is affine in the product. This is the
three-variable case of the degree argument in the half-degree
principle for symmetric polynomials (Timofte, Riener). We give a
direct proof by summing monomials over the six permutations.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open MvPolynomial

private theorem power_terms (s p : ℝ) {i : ℕ} (hi : i ≤ 5) :
    ∃ a b : ℝ, (i ≤ 2 → b = 0) ∧ ∀ x y z : ℝ, x + y + z = s →
      x * y + y * z + z * x = p → x ^ i + y ^ i + z ^ i = a + b * (x * y * z) := by
  interval_cases i
  · refine ⟨3, 0, fun _ => rfl, ?_⟩
    intros
    ring
  · refine ⟨s, 0, fun _ => rfl, ?_⟩
    rintro x y z rfl rfl
    ring
  · refine ⟨s ^ 2 - 2 * p, 0, fun _ => rfl, ?_⟩
    rintro x y z rfl rfl
    ring
  · refine ⟨s ^ 3 - 3 * s * p, 3, by omega, ?_⟩
    rintro x y z rfl rfl
    ring
  · refine ⟨s ^ 4 - 4 * s ^ 2 * p + 2 * p ^ 2, 4 * s, by omega, ?_⟩
    rintro x y z rfl rfl
    ring
  refine ⟨s ^ 5 - 5 * s ^ 3 * p + 5 * s * p ^ 2, 5 * (s ^ 2 - p), by omega, ?_⟩
  rintro x y z rfl rfl
  ring

private theorem power_pair (s p : ℝ) {i j : ℕ} (h : i + j ≤ 5) :
    ∃ a b : ℝ, (i + j ≤ 2 → b = 0) ∧ ∀ x y z : ℝ, x + y + z = s →
      x * y + y * z + z * x = p →
      (x ^ i + y ^ i + z ^ i) * (x ^ j + y ^ j + z ^ j) = a + b * (x * y * z) := by
  obtain ⟨a, b, l, u⟩ := power_terms s p (show i ≤ 5 by omega)
  obtain ⟨c, d, r, v⟩ := power_terms s p (show j ≤ 5 by omega)
  refine ⟨a * c, b * c + a * d, ?_, ?_⟩
  · intro
    rw [l (by omega), r (by omega)]
    ring
  intro x y z hs hp
  rw [u x y z hs hp, v x y z hs hp]
  rcases (show i ≤ 2 ∨ j ≤ 2 by omega) with h' | h'
  · rw [l h']
    ring
  rw [r h']
  ring

private theorem power_triple (s p : ℝ) {i j k : ℕ} (h : i + j + k ≤ 5) :
    ∃ a b : ℝ, ∀ x y z : ℝ, x + y + z = s → x * y + y * z + z * x = p →
      (x ^ i + y ^ i + z ^ i) * (x ^ j + y ^ j + z ^ j) * (x ^ k + y ^ k + z ^ k) =
        a + b * (x * y * z) := by
  obtain ⟨a, b, l, u⟩ := power_pair s p (show i + j ≤ 5 by omega)
  obtain ⟨c, d, r, v⟩ := power_terms s p (show k ≤ 5 by omega)
  refine ⟨a * c, b * c + a * d, ?_⟩
  intro x y z hs hp
  rw [u x y z hs hp, v x y z hs hp]
  rcases (show i + j ≤ 2 ∨ k ≤ 2 by omega) with h' | h'
  · rw [l h']
    ring
  rw [r h']
  ring

/-- Symmetrize a monomial of degree at most five. Inclusion-exclusion
removes the repeated indices from a product of three power sums. -/
theorem symmetric_monomial (s p : ℝ) {i j k : ℕ} (h : i + j + k ≤ 5) :
    ∃ a b : ℝ, ∀ x y z : ℝ, x + y + z = s → x * y + y * z + z * x = p →
      x ^ i * y ^ j * z ^ k + y ^ i * x ^ j * z ^ k + x ^ i * z ^ j * y ^ k +
        z ^ i * y ^ j * x ^ k + y ^ i * z ^ j * x ^ k + z ^ i * x ^ j * y ^ k =
          a + b * (x * y * z) := by
  obtain ⟨a, b, t⟩ := power_triple s p h
  obtain ⟨c, d, _, u⟩ := power_pair s p (i := i + j) (j := k) h
  obtain ⟨e, f, _, v⟩ := power_pair s p (show i + k + j ≤ 5 by omega)
  obtain ⟨g, l, _, w⟩ := power_pair s p (show j + k + i ≤ 5 by omega)
  obtain ⟨m, n, _, r⟩ := power_terms s p h
  refine ⟨a - c - e - g + 2 * m, b - d - f - l + 2 * n, ?_⟩
  intro x y z hs hp
  have uu := u x y z hs hp
  have vv := v x y z hs hp
  have ww := w x y z hs hp
  have rr := r x y z hs hp
  simp only [pow_add] at uu vv ww rr
  linear_combination t x y z hs hp - uu - vv - ww + 2 * rr

end Zitter.Spectroscopy
