/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.KondoTransform

/-!
# Kummer reduction of the integrated equation

For any c > 0 take k = (1 + √(1 + 4c))/2. With U = x^k Y,
the remaining equation is Kummer's equation with a = k-c,
b = 2k. The determinant test is over the reals and uses the
values of any two independent basis solutions and their derivatives.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {x c k : ℝ} {U V Y Z : ℝ → ℝ}

theorem kondo_indicial (hc : 0 < c) :
    let k := (1 + √(1 + 4 * c)) / 2
    k ^ 2 - k = c := by
  intro k
  unfold k
  linear_combination (Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * c)) / 4

/-- The integrated variable and its derivative give a Kummer pair. -/
theorem moment_to_kummer (hx : 0 < x) (hk : k ^ 2 - k = c)
    (du : HasDerivAt U (V x) x)
    (dv : HasDerivAt V (V x - kondoSlope c U x) x) :
    let A (t : ℝ) := U t / t ^ k
    let B (t : ℝ) := (V t - k * U t / t) / t ^ k
    HasDerivAt A (B x) x ∧
    HasDerivAt B (((k - c) * A x - (2 * k - x) * B x) / x) x := by
  intro A B
  have de := hasDerivAt_id' x
  have dr := de.rpow_const (p := k) (Or.inl hx.ne')
  have h : x ^ k ≠ 0 := (Real.rpow_pos_of_pos hx k).ne'
  constructor
  · refine (du.fun_div dr h).congr_deriv ?_
    unfold B
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  · refine ((dv.sub ((du.const_mul k).fun_div de hx.ne')).fun_div dr h).congr_deriv ?_
    simp only [A, B, kondoSlope, Pi.sub_apply, ← hk, Real.rpow_sub_one hx.ne']
    field_simp
    ring

/-- Every Kummer pair transforms back, without a division by x - 1. -/
theorem kummer_to_moment (hx : 0 < x) (hk : k ^ 2 - k = c)
    (dy : HasDerivAt Y (Z x) x)
    (dz : HasDerivAt Z (((k - c) * Y x - (2 * k - x) * Z x) / x) x) :
    let A (t : ℝ) := t ^ k * Y t
    let B (t : ℝ) := t ^ k * (Z t + k * Y t / t)
    HasDerivAt A (B x) x ∧ HasDerivAt B (B x - kondoSlope c A x) x := by
  intro A B
  have de := hasDerivAt_id' x
  have dr := de.rpow_const (p := k) (Or.inl hx.ne')
  constructor
  · refine (dr.fun_mul dy).congr_deriv ?_
    unfold B
    rw [Real.rpow_sub_one hx.ne']
    field_simp
    ring
  · refine (dr.fun_mul (dz.add ((dy.const_mul k).fun_div de hx.ne'))).congr_deriv ?_
    simp only [A, B, kondoSlope, Pi.add_apply, ← hk, Real.rpow_sub_one hx.ne']
    field_simp
    ring

theorem kummer_boundaries (hx : 0 < x) (k c : ℝ) (Y Z : ℝ → ℝ) :
    let A := x ^ k * Y x
    let B := x ^ k * (Z x + k * Y x / x)
    ((x - c) * A - x * B = 0 ↔ (x - k - c) * Y x - x * Z x = 0) ∧
    (A = 0 ↔ Y x = 0) := by
  intro A B
  have hp := (Real.rpow_pos_of_pos hx k).ne'
  have h1 : (x - c) * A - x * B = x ^ k * ((x - k - c) * Y x - x * Z x) := by
    unfold A B
    field_simp
    ring
  simp [h1, A, hp]

/-- For two basis functions with boundary rows (a, b) and (r, s),
the finite two-boundary problem has a nonzero coefficient pair
exactly when its determinant vanishes. -/
theorem kummer_determinant (a b r s : ℝ) :
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 ∧ r * u + s * v = 0) ↔
      a * s - b * r = 0 := by
  constructor
  · rintro ⟨u, v, h, h1, h2⟩
    rcases h with h | h
    · apply mul_right_cancel₀ h
      linear_combination s * h1 - b * h2
    · apply mul_right_cancel₀ h
      linear_combination a * h2 - r * h1
  · intro he
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      by_cases h : s = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by ring, by simp [h]⟩
      · exact ⟨s, -r, Or.inl h, by ring, by ring⟩
    · refine ⟨b, -a, ?_, by ring, by linear_combination -he⟩
      by_cases hb : b = 0
      · exact Or.inr (neg_ne_zero.mpr (fun ha => h ⟨ha, hb⟩))
      · exact Or.inl hb

end Zitter.MassScale
