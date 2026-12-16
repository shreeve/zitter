/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Counting invariant scalar modes

Average squared distance tents over the circle and take the square
root. The geometric steps are given in the companion note. The volume
comparison, layer representation, energy estimate and spectral min-max
test below specify the inputs to the count.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval


/-- The layer integral of a squared distance tent in dimension n,
using the Bishop-Gromov lower bound for concentric balls. -/
theorem tent_mass {n : ℕ} {V : ℝ} {B : ℝ → ℝ}
    (hi : IntervalIntegrable (fun x => 2 * (1 - x) * B x) volume 0 1)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, V * x ^ n ≤ B x) :
    2 * V / (((n : ℝ) + 1) * (n + 2 : ℝ)) ≤ ∫ x in (0 : ℝ)..1, 2 * (1 - x) * B x := by
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (f := fun x : ℝ => 2 * V * (x ^ n - x ^ (n + 1)))
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hi
    (fun x hx => by
      rw [show 2 * V * (x ^ n - x ^ (n + 1)) = 2 * (1 - x) * (V * x ^ n) by ring]
      exact mul_le_mul_of_nonneg_left (hv x hx) (by linarith [hx.2]))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_pow, integral_pow] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Use k+1 disjoint orbit tents at radius D/(2k). The spectral
min-max principle gives a nonzero combination with Rayleigh quotient
at least ℓ, the eigenvalue at index k with the constant at index zero. -/
theorem neutral_tower {n k : ℕ} {D r ℓ : ℝ}
    (hk : 2 * (k : ℝ) * r = D)
    (V N E : Fin (k + 1) → ℝ)
    (hm : ∀ i, 2 * V i / (((n : ℝ) + 1) * (n + 2 : ℝ)) ≤ N i)
    (he : ∀ i, r ^ 2 * E i ≤ V i)
    (ht : ∃ a : Fin (k + 1) → ℝ, 0 < ∑ i, a i ^ 2 * N i ∧
      ℓ * (∑ i, a i ^ 2 * N i) ≤ ∑ i, a i ^ 2 * E i) :
    D ^ 2 * ℓ ≤ 2 * (n + 1 : ℝ) * (n + 2 : ℝ) * (k : ℝ) ^ 2 := by
  obtain ⟨a, ha, hl⟩ := ht
  have hb : 2 * r ^ 2 * (∑ i, a i ^ 2 * E i) ≤
      ((n + 1 : ℝ) * (n + 2 : ℝ)) * (∑ i, a i ^ 2 * N i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    have hv := (div_le_iff₀ (by positivity)).mp (hm i)
    have hh : 2 * r ^ 2 * E i ≤ ((n + 1 : ℝ) * (n + 2 : ℝ)) * N i := by linarith [he i]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (a i))]
  have h0 : 2 * r ^ 2 * ℓ ≤ (n + 1 : ℝ) * (n + 2 : ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hb
  rw [← hk]
  linarith only [mul_le_mul_of_nonneg_left h0 (sq_nonneg (2 * k : ℝ))]

/-- If Dm exceeds 22 million in six dimensions, the first
two million positive invariant scalar eigenvalues lie below m².
The first scale is less than m/2000000. -/
theorem six_tower {m D : ℝ} {ℓ : ℕ → ℝ}
    (h : 22000000 < m * D)
    (ht : ∀ k : ℕ, 0 < k → D ^ 2 * ℓ k ≤ 2 * 7 * 8 * (k : ℝ) ^ 2) :
    ℓ 1 < (m / 2000000) ^ 2 ∧ ∀ k : ℕ, k ∈ Icc 1 2000000 → ℓ k < m ^ 2 := by
  have he : (22000000 : ℝ) ^ 2 < (m * D) ^ 2 := by gcongr
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    have h1 := ht 1 Nat.one_pos
    norm_num at h1
    linarith only [h1, he]
  · intro k hk
    have hu : (k : ℝ) ^ 2 ≤ (2000000 : ℝ) ^ 2 := by
      gcongr
      exact_mod_cast hk.2
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [he, ht k hk.1, hu]

end Zitter.MassScale
