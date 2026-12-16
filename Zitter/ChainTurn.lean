/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainRatio

/-!
# Certified index of the least term

The whole inverse coupling window [137.035,137.037] contains the chosen
rubidium recoil interval. A common lower bound d ≥ 10⁻⁸ includes the
electron, muon and tau with the mass ratios used in LeptonPrediction.
These inputs refer to QED leptons only, with no other vacuum effects.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {R : ℝ}

private theorem shift_bound (hd : ∀ i, 0.00000001 ≤ S.d i) : shift S ≤ 22 := by
  have e : exp (-20) ≤ 0.00000001 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h : (2.7:ℝ) ^ 20 ≤ exp 20 := by
      rw [show exp 20 = exp 1 ^ 20 by simp]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    norm_num
    linarith
  rw [shift, div_le_iff₀ (count_pos S), mul_comm]
  have q (i : Fin S.count) : 5/3 - log (S.d i) ≤ 22 := by
    linarith [(le_log_iff_exp_le (S.bounds i).1).mpr (e.trans (hd i))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => q i)

private theorem error_bound (hd : ∀ i, 0.00000001 ≤ S.d i) :
    error S ≤ 600000000 := by
  rw [error, div_le_iff₀ (count_pos S), mul_comm]
  have q (i : Fin S.count) : 6 / S.d i ≤ 600000000 := by
    rw [div_le_iff₀ (S.bounds i).1]
    linarith [hd i]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => q i)

/-- This many orders suffice for a relative error below one part per million
even with all masses at the extremes allowed here. -/
theorem tail_constant (hd : ∀ i, 0.00000001 ≤ S.d i) :
    2 * error S * exp (2 * shift S) * (2 / 3) ^ 256 ≤ 0.000001 := by
  have h : exp (2 * shift S) ≤ 3 ^ 44 := by
    refine le_trans (b := exp 44) (exp_le_exp.mpr (by linarith [shift_bound S hd])) ?_
    rw [show exp 44 = exp 1 ^ 44 by simp]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have p := error_pos S
  refine le_trans (b := 2 * 600000000 * 3^44 * (2 / 3 : ℝ)^256) ?_ (by norm_num)
  gcongr
  exact error_bound S hd

/-- The measured coupling lies comfortably between adjacent thresholds. -/
theorem coupling_window (hR : R ∈ Icc 137.035 137.037) :
    6*π*R ∈ Ioo (2583.04 : ℝ) 2583.1 := by
  have p : 0 < R := by linarith [hR.1]
  constructor
  · linarith [mul_le_mul pi_gt_d20.le hR.1 (by norm_num) pi_pos.le]
  linarith [mul_le_mul pi_lt_d20.le hR.2 p.le (by norm_num)]

/-- Exact test for the last decrease and first increase. All smaller
indices decrease and all larger ones increase by log convexity. -/
theorem turn (hd : ∀ i, 0.00000001 ≤ S.d i) (hR : R ∈ Icc 137.035 137.037)
    (k : ℕ) (hk : 256 ≤ k) (left : S.count * (k + 1) ≤ 2583)
    (right : 2584 ≤ S.count * (k + 2)) :
    (∀ n < k + 1, contribution S (1/R) (n + 1) < contribution S (1/R) n) ∧
    (∀ n ≥ k + 1, contribution S (1/R) n < contribution S (1/R) (n + 1)) := by
  have p : 0 < R := by linarith [hR.1]
  have a : (S.count : ℝ) * ((k:ℝ)+1) ≤ 2583 := by exact_mod_cast left
  have b : 2584 ≤ (S.count : ℝ) * ((k:ℝ)+2) := by exact_mod_cast right
  have u := coupling_window hR
  have c (j : ℕ) (hj : 256 ≤ j) := ratio_bounds S
    (show 0 < 1/R by positivity) (by norm_num) (by norm_num) (tail_constant S hd) hj
  apply global_turn S (by positivity) k
  · refine (c k hk).2.trans_lt ?_
    field_simp
    linarith only [a, u.1]
  refine lt_of_lt_of_le ?_ (c (k+1) (by omega)).1
  push_cast
  field_simp
  linarith only [b, u.2]

/-- For electron bubbles the minimum is at 2583 insertions (2584 loops). -/
theorem electron_turn (hR : R ∈ Icc 137.035 137.037) :
    (∀ n < 2583, contribution electron (1/R) (n + 1) < contribution electron (1/R) n) ∧
    (∀ n ≥ 2583, contribution electron (1/R) n < contribution electron (1/R) (n + 1)) :=
  turn electron (fun _ => by change (0.00000001:ℝ) ≤ 1; norm_num) hR 2582
    (by decide) (by decide) (by decide)

/-- With three species the minimum is at 861 insertions (862 loops).
It is uniform on the full mass window in the hypothesis. -/
theorem three_turn (hc : S.count = 3) (hd : ∀ i, 0.00000001 ≤ S.d i)
    (hR : R ∈ Icc 137.035 137.037) :
    (∀ n < 861, contribution S (1/R) (n + 1) < contribution S (1/R) n) ∧
    (∀ n ≥ 861, contribution S (1/R) n < contribution S (1/R) (n + 1)) :=
  turn S hd hR 860 (by decide) (by rw [hc]) (by rw [hc]; decide)

end Zitter.BubbleChain
