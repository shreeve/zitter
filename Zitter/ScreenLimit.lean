/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenAgreement
import Zitter.LogScreen

/-!
# A single ultraviolet constant and a uniform rate

The solution at a finite cutoff and the common limiting value
are distinct objects. The shrinking diameter estimate proves
convergence without assuming uniqueness at a fixed cutoff.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- The explicit error is exponentially small in log squared momentum. -/
theorem screen_error_tendsto :
    Tendsto (fun N : ℝ => 300 * (N + 1) ^ 7 / exp N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => N + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp h1).const_mul (300 * exp 1)
  rw [mul_zero] at h
  refine h.congr (fun N => ?_)
  simp only [Function.comp_apply, exp_neg, exp_add]
  field_simp

private theorem samples (n : ℕ) :
    ∃ T : ℝ, (n : ℝ) + 86 ≤ T ∧ ∃ M J, RunningGap T (logScreen (n + 110)) logSlope M J := by
  obtain ⟨t, ht, m, j, g, _⟩ := log_screen_exists
    (s := (n : ℝ) + 110) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1 := (log_screen_tail (n + 110) t).1
  have h2 := ((g.endpoint ht.1.le).1).2
  have h3 : 1 / exp t ≤ 1 := (div_le_one (exp_pos t)).mpr (one_le_exp g.duration)
  exact ⟨t, by linarith, m, j, g⟩

/-- There is one common limiting inverse coupling for all the allowed
one-species kernels with arbitrarily long positive branches. The same
constant controls every finite solution. Existence is obtained from
the regulated logarithm, independently of the comparison hypothesis. -/
theorem screen_limit :
    ∃! d : ℝ, d ∈ Icc 4.71348682572 4.713486828 ∧
      ∀ (T : ℝ) (W H M J : ℝ → ℝ), RunningGap T W H M J → 86 ≤ T →
        |W (exp T) - d| ≤ 300 * (T + 1) ^ 7 / exp T := by
  choose T ht M J g using samples
  let A (n : ℕ) := logScreen (n + 110) (exp (T n))
  have hs (n : ℕ) : 86 ≤ T n := by linarith [ht n, Nat.cast_nonneg (α := ℝ) n]
  have hu : Tendsto (fun n : ℕ => (n : ℝ) + 86) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto T atTop atTop := tendsto_atTop_mono ht hu
  have hc : CauchySeq A := by
    refine cauchySeq_of_le_tendsto_0 _ ?_ (screen_error_tendsto.comp hu)
    intro n m k hn hm
    rw [Real.dist_eq]
    have e := (g n).agreement (g m) (N := (k : ℝ) + 86)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [ht n, show (k : ℝ) ≤ n from Nat.cast_le.mpr hn])
      (by linarith [ht m, show (k : ℝ) ≤ m from Nat.cast_le.mpr hm])
    exact e
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hc
  have hb : d ∈ Icc 4.71348682572 4.713486828 :=
    isClosed_Icc.mem_of_tendsto hd (Eventually.of_forall fun n =>
      Ioo_subset_Icc_self ((g n).endpoint (hs n)).1)
  refine ⟨d, ⟨hb, ?_⟩, ?_⟩
  · intro t W H U V p h
    apply le_of_tendsto (hd.const_sub (W (exp t))).abs
    filter_upwards [hl.eventually (eventually_ge_atTop t)] with n hn
    have e := p.agreement (g n) h le_rfl hn
    exact e
  · rintro y ⟨_, hy⟩
    have he : |d - y| ≤ 0 := le_of_tendsto_of_tendsto
      (hd.sub_const y).abs (screen_error_tendsto.comp hl)
      (Eventually.of_forall fun n => hy _ _ _ _ _ (g n) (hs n))
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

/-- All pairs of long solutions differ in inverse coupling by less
than 10⁻²¹. This compares solutions without knowing the limiting constant
to that precision. -/
theorem RunningGap.spread {T S : ℝ} {W H M J U K P Q : ℝ → ℝ}
    (p : RunningGap T W H M J) (q : RunningGap S U K P Q)
    (ht : 86 ≤ T) (hs : 86 ≤ S) : |W (exp T) - U (exp S)| < 1 / 10 ^ 21 := by
  refine (p.agreement q le_rfl ht hs).trans_lt ?_
  rw [div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  have he : (2.718 : ℝ) ^ 86 ≤ exp 86 := by
    simpa [← exp_natCast_mul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718)
        (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 86
  linarith

end Zitter.MassScale
