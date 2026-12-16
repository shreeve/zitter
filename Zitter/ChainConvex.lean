/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainIntegral

/-!
# Why two adjacent comparisons decide the global least term

Each magnetic coefficient is a positive moment with the same weight.
The integral of a square proves log convexity. This makes the ratios of
successive terms nondecreasing, regardless of the charged masses.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {α : ℝ}

private theorem square_integral (n : ℕ) (x : ℝ) :
    0 ≤ moment S (n + 2) - 2*x * moment S (n + 1) + x^2 * moment S n := by
  have a := moment_int S (n + 2)
  have b := (moment_int S (n + 1)).const_mul (2*x)
  have c := (moment_int S n).const_mul (x^2)
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub a b,
    ← integral_add (f := fun t => curve S t ^ (n + 2) * exp (-2*t) -
    2*x * (curve S t ^ (n + 1) * exp (-2*t))) (a.sub b) c]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have j : 0 ≤ curve S t := (mean_bounds S ht).1.1
  have h : 0 ≤ (curve S t - x)^2 * curve S t^n * exp (-2*t) := by positivity
  rw [Pi.zero_apply, pow_succ, pow_succ]
  linarith only [h]

theorem moment_log_convex (n : ℕ) :
    moment S (n + 1)^2 ≤ moment S n * moment S (n + 2) := by
  have a := moment_pos S n
  have h := square_integral S n (moment S (n + 1) / moment S n)
  field_simp at h
  linarith only [h]

/-- Ratio of consecutive terms for positive coupling. -/
def ratio (α : ℝ) (n : ℕ) :=
  S.count * α / (3*π) * (moment S (n + 1) / moment S n)

theorem ratio_eq (hα : 0 < α) (n : ℕ) :
    ratio S α n = contribution S α (n + 1) / contribution S α n := by
  have p := count_pos S
  have m := moment_pos S n
  unfold ratio contribution
  rw [pow_succ]
  field_simp

theorem ratio_mono (hα : 0 < α) : Monotone (ratio S α) := by
  have a := count_pos S
  apply monotone_nat_of_le_succ
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (moment_pos S n) (moment_pos S (n + 1)), mul_comm _ (moment S n)]
  exact (sq _).symm.trans_le (moment_log_convex S n)

/-- A change from decrease to increase at k is necessarily global. -/
theorem global_turn (hα : 0 < α) (k : ℕ)
    (l : ratio S α k < 1) (u : 1 < ratio S α (k + 1)) :
    (∀ n < k + 1, contribution S α (n + 1) < contribution S α n) ∧
    (∀ n ≥ k + 1, contribution S α n < contribution S α (n + 1)) := by
  have h := ratio_mono S hα
  constructor
  · intro n hn
    have r := (h (Nat.le_of_lt_succ hn)).trans_lt l
    rwa [ratio_eq S hα, div_lt_one (contribution_pos S hα n)] at r
  intro n hn
  have r := u.trans_le (h hn)
  rwa [ratio_eq S hα, one_lt_div (contribution_pos S hα n)] at r

/-- At a strict turn the minimum is unique, so every other candidate fails. -/
theorem unique_minimum {k : ℕ}
    (h : (∀ n < k, contribution S α (n + 1) < contribution S α n) ∧
         (∀ n ≥ k, contribution S α n < contribution S α (n + 1))) (m : ℕ) (hm : m ≠ k) :
    contribution S α k < contribution S α m := by
  rcases lt_or_gt_of_ne hm with hmk | hkm
  · suffices aux : ∀ n, m < n → n ≤ k → contribution S α n < contribution S α m from
      aux k hmk le_rfl
    intro n
    induction n with
    | zero => omega
    | succ i ih =>
      intro hi hk
      have p := h.1 i (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | t
      · exact p
      exact p.trans (ih t (by omega))
  induction m with
  | zero => omega
  | succ i ih =>
    have p := h.2 i (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | t
    · exact p
    exact (ih t.ne' t).trans p

end Zitter.BubbleChain
