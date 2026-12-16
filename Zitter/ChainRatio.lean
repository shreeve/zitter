/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainConvex

/-!
# Locating the turnover from finite error bounds

The large-order behavior used here follows from the exact mass-dependent
profile. The bounds refer to one class of diagrams and do not assign a sum
to the divergent series.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {α δ : ℝ} {k n : ℕ}

theorem principal_pos (n : ℕ) : 0 < principal S n := by
  unfold principal
  positivity

theorem principal_step (n : ℕ) :
    principal S (n + 1) = ((n:ℝ) + 1) / 2 * principal S n := by
  unfold principal
  rw [Nat.factorial_succ, pow_succ 2 (n+1)]
  push_cast
  ring

/-- Relative correction to the factorial leading term, with no hidden constant. -/
theorem relative_error (hn : 0 < n) :
    moment S n ∈ Icc (principal S n)
      ((1 + 2 * error S * exp (2 * shift S) * (2/3)^n) * principal S n) := by
  obtain _ | m := n
  · omega
  obtain ⟨l,u⟩ := moment_band S m
  refine ⟨l, u.trans_eq ?_⟩
  unfold principal
  rw [neg_mul, exp_neg, add_mul, one_mul, div_pow, pow_succ 2 (m+1)]
  field_simp

/-- A single check at a finite index controls all later moments. -/
theorem relative_tail (hk : 0 < k)
    (h : 2 * error S * exp (2 * shift S) * (2 / 3) ^ k ≤ δ) (hn : k ≤ n) :
    moment S n ∈ Icc (principal S n) ((1 + δ) * principal S n) := by
  have a := relative_error S (hk.trans_le hn)
  have e := error_pos S
  have p := principal_pos S n
  refine ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) p.le)⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity)) h

/-- A rigorous comparison of neighbours, valid throughout the tail. -/
theorem ratio_bounds (hα : 0 < α) (hd : 0 ≤ δ) (hk : 0 < k)
    (h : 2 * error S * exp (2 * shift S) * (2 / 3) ^ k ≤ δ) (hn : k ≤ n) :
    ratio S α n ∈ Icc
      (S.count * α / (6*π) * ((n:ℝ)+1) / (1+δ))
      (S.count * α / (6*π) * ((n:ℝ)+1) * (1+δ)) := by
  have a := relative_tail S hk h hn
  have b := relative_tail S hk h (Nat.le_succ_of_le hn)
  have p := principal_pos S n
  have q := principal_pos S (n + 1)
  have s := count_pos S
  have m := moment_pos S n
  have w : 0 ≤ S.count * α / (3*π) := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div₀ (moment_pos S _).le b.1 m a.2) w)
    rw [principal_step]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) b.2 p a.1) w).trans_eq ?_
  rw [principal_step]
  field_simp
  ring

/-- The perturbative terms grow without bound for every positive coupling. -/
theorem terms_grow (hα : 0 < α) :
    Tendsto (contribution S α) atTop atTop := by
  let D := 2 * error S * exp (2*shift S) * (2/3)^1
  have e := error_pos S
  have d : 0 ≤ D := by unfold D; positivity
  have p := count_pos S
  have g : Tendsto (fun n : ℕ => S.count * α / (6*π) * ((n:ℝ)+1) / (1+D))
      atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    exact Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (g.eventually (eventually_ge_atTop 2))
  let j := k+1
  have u : ∀ n ≥ j, 2 * contribution S α n ≤ contribution S α (n+1) := by
    intro n hn
    have q := (hk n (by unfold j at hn; omega)).trans (ratio_bounds S hα d
      (k := 1) one_pos (le_refl D) (by unfold j at hn; omega : 1 ≤ n)).1
    rwa [ratio_eq S hα, le_div_iff₀ (contribution_pos S hα n)] at q
  have a : ∀ i : ℕ, (2:ℝ)^i * contribution S α j ≤ contribution S α (i + j) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.succ_add]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (u (i+j) (by omega))
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (contribution_pos S hα j)
  exact (tendsto_add_atTop_iff_nat j).mp (tendsto_atTop_mono a t)

theorem no_sum (hα : 0 < α) : ¬ Summable (contribution S α) := by
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop (terms_grow S hα) 0 h.tendsto_atTop_zero

end Zitter.BubbleChain
