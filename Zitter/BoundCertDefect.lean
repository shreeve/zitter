/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertChart

/-!
# The radial Dirac differential error as a scalar expression
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem chart_size (s : x ≠ 0 ∨ 0 < y) : 0 < x ^ 2 + y ^ 2 := by
  rcases s with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h)

theorem chart_double (s : x ≠ 0 ∨ 0 < y) (a : ℝ) :
    (1 - cos (2 * chart x y) + a * sin (2 * chart x y)) * (x ^ 2 + y ^ 2) =
      2 * y * (y + a * x) := by
  by_cases i : x = 0
  · subst x
    rw [chart_top _ (s.resolve_left (by simp)),zero_div,arctan_zero,sub_zero,
      show 2 * (π / 2) = π by ring,cos_pi,sin_pi]
    ring
  have b : 2 * chart x y = 2 * arctan (y / x) ∨
      2 * chart x y = 2 * arctan (y / x) + 2 * π := by
    rcases lt_or_gt_of_ne i with l|l
    · right
      rw [chart_left l]
      ring
    exact .inl (by rw [chart_right l])
  have j : (1 - cos (2 * arctan (y / x)) + a * sin (2 * arctan (y / x))) *
      (x ^ 2 + y ^ 2) = 2 * y * (y + a * x) := by
    rw [double_atan]
    field_simp
  rcases b with h|h
  · rw [h,j]
  rw [h,cos_add_two_pi,sin_add_two_pi,j]

/-- Equation error for the trial direction (p,z q) in x=r/d,
with scaled screening length delta=z*d and w=z^2. -/
def defect (k δ w : ℝ) (P Q A D : ℝ → ℝ) (x : ℝ) :=
  exp (-x) * (P x ^ 2 + w * Q x ^ 2) + 2 * δ * x * Q x ^ 2 +
    2 * k * P x * Q x - x * (P x * D x - A x * Q x)

def turn (P Q A D : ℝ → ℝ) (z d r : ℝ) :=
  (P (r / d) * (z * (D (r / d) * (1 / d))) -
    A (r / d) * (1 / d) * (z * Q (r / d))) /
    (P (r / d) ^ 2 + (z * Q (r / d)) ^ 2)

end Zitter.BoundElectron.Parity
