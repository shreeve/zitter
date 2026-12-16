/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapCompensation

/-!
# A finite error bound for the exponential hierarchy

For a ratio spanning many orders of magnitude the positive solution
at zero source forces the interaction into a narrow interval, without
a small-mass replacement in the denominator.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {k a u L : ℝ} {M P : ℝ → ℝ}

private theorem top_bound (hk : 0 < k) (hu : k ≤ 1 / 10) :
    π / k - 2 ≤ gapPhase k 1 ∧ gapPhase k 1 ≤ π / k - 3 / 2 := by
  have hp := sin_le (arctan_nonneg.mpr (show 0 ≤ 2 * k by positivity))
  rw [sin_arctan] at hp
  have hs : √(1 + (2 * k) ^ 2) ≤ 4 / 3 := (sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have hl : 3 / 2 * k ≤ arctan (2 * k) := by
    refine le_trans ?_ hp
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [gapPhase_top hk, sub_div]
  have hh := arctan_le_self (by positivity : 0 ≤ 2 * k)
  have hl' := (le_div_iff₀ hk).mpr hl
  have hh' := (div_le_iff₀ hk).mpr hh
  constructor <;> linarith

private theorem small_frequency (hk : 0 < k) (ha : a = 1 / 4 + k ^ 2)
    (ht : 64 ≤ π / k + a * (1 / k) ^ 2) : k ≤ 1 / 10 := by
  by_contra! he
  have hu : π / k ≤ 32 := by rw [div_le_iff₀ hk]; linarith [pi_lt_d2]
  have hv : a * (1 / k) ^ 2 ≤ 26 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem delay_constant {z : ℝ} (hz : 0 < z) (hz' : z ≤ 11 / 4) (ha : a ≤ 13 / 50) :
    a * (z ^ 2 + 2 * 1 * z + 2 * 1 ^ 2) ≤ z + 3 / 2 := by
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ z ^ 2 + 2 * 1 * z + 2 * 1 ^ 2)
  nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz')]

/-- Quantitative nonlinear Miransky scaling for a long band.
For k² = a−1/4 the logarithm of the squared cutoff ratio differs
from π/k by between −15/4 and zero, uniformly in k. -/
theorem LadderGap.hierarchy (h : LadderGap (fun _ => a) L 0 M P)
    (hk : 0 < k) (ha : a = 1 / 4 + k ^ 2)
    (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) (ht : 64 ≤ log L - log u) :
    log L - log u ∈ Icc (π / k - 15 / 4) (π / k) := by
  let w (t : ℝ) := -P t / (t * M t)
  let Y (t : ℝ) := gapPhase k (w t)
  let D (t : ℝ) := a * (M t ^ 2 / (t + M t ^ 2)) * (1 / ((w t - 1 / 2) ^ 2 + k ^ 2))
  have ha' : 0 < a := by rw [ha]; positivity
  have hp := hu.1
  have hl := h.cutoff
  have ho := (h.order (fun _ _ => ha'.le) hm).2
  have sub : Icc u L ⊆ Icc 0 L := Icc_subset_Icc_left hp.le
  have hL := hm L ⟨hl.le, le_rfl⟩
  have cy : ContinuousOn Y (Icc u L) := by
    have cw : ContinuousOn w (Icc u L) :=
      (h.flux.mono sub).neg.div (continuousOn_id.mul (h.mass.mono sub)) (fun t hh =>
        (mul_pos (hp.trans_le hh.1) (hm t (sub hh))).ne')
    exact ((continuous_arctan.comp_continuousOn
      ((cw.sub continuousOn_const).div_const k)).add continuousOn_const).div_const k
  have dy (t : ℝ) (hh : t ∈ Ioo u L) : HasDerivAt Y ((1 - D t) / t) t :=
    h.phase_deriv hk ha ⟨hp.trans hh.1, hh.2⟩ (hm t (sub (Ioo_subset_Icc_self hh)))
  have hn (t : ℝ) (hh : t ∈ Ioo u L) : 0 ≤ D t := by
    have ht' := hp.trans hh.1
    unfold D
    positivity
  have hf (t : ℝ) (hh : t ∈ Ioo u L) :
      a * (M t ^ 2 / (t + M t ^ 2)) ≤ a * (u / t) := by
    have ht' := hp.trans hh.1
    have hmt := sub (Ioo_subset_Icc_self hh)
    have hs : M t ^ 2 ≤ u := by
      nlinarith [hm t hmt, ho (Ioc_subset_Icc_self hu) hmt hh.1.le]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hw : w L = 1 := by
    rw [show w L = -P L / (L * M L) from rfl, div_eq_iff (by positivity)]
    linarith [h.uv]
  have htop : Y L = gapPhase k 1 := by unfold Y; rw [hw]
  have hy := gapPhase_pos hk (w u)
  change 0 < Y u at hy
  have hsmall : k ≤ 1 / 10 := by
    have hs (t : ℝ) (hh : t ∈ Ioo u L) : D t ≤ a * (u / t) * (1 / k + 0 * (log t - log u)) ^ 2 := by
      have ht' := hp.trans hh.1
      rw [zero_mul, add_zero, div_pow, one_pow]
      unfold D
      apply mul_le_mul (hf t hh) _ (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    have hh := phase_delay hu cy dy ha'.le hs
    rw [htop, gapPhase_top hk, sub_div] at hh
    have hab := div_nonneg (arctan_nonneg.mpr (show 0 ≤ 2 * k by positivity)) hk.le
    exact small_frequency hk ha (by linarith)
  have ha2 : a ≤ 13 / 50 := by nlinarith
  have hy0 : Y u ≤ 121 / 50 := gapPhase_start hk
    (by linarith [(h.crossing_slope ha' hm hu he).2])
  have had := phase_advance hp cy dy hn
  have hs (t : ℝ) (hh : t ∈ Ioo u L) :
      D t ≤ a * (u / t) * (Y u + 1 * (log t - log u)) ^ 2 := by
    have ht' := hp.trans hh.1
    unfold D
    apply mul_le_mul (hf t hh) _ (by positivity) (by positivity)
    apply le_trans (gapPhase_delay hk (w t))
    rw [one_mul]
    exact pow_le_pow_left₀ (gapPhase_pos hk _).le (had t (Ioo_subset_Icc_self hh)) _
  have hh := phase_delay hu cy dy ha'.le hs
  have hb := top_bound hk hsmall
  constructor
  · have hr : u ≤ 64 * u := by linarith
    have hr' : 0 < 64 * u := by positivity
    have hm64 : 64 * u ≤ L := by
      apply (log_le_log_iff hr' hl).mp
      rw [log_mul (by norm_num) hp.ne', show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
      push_cast
      linarith [log_two_lt_d9]
    have h64 : Y (64 * u) ≤ log (64 * u) - log u + 7 / 4 :=
      h.early_delay hk hsmall ha hm hp he hm64 cy
        (fun t hh' => (had t hh').trans (add_le_add_left hy0 _))
    have hi : Ioo (64 * u) L ⊆ Ioo u L := Ioo_subset_Ioo_left hr
    have htail := phase_advance (D := D) hr' (cy.mono (Icc_subset_Icc_left hr))
      (fun t h' => dy t (hi h')) (fun t h' => hn t (hi h')) L ⟨hm64, le_rfl⟩
    linarith only [htail, htop, hb.1, h64]
  · linarith only [hh, htop, hb.2, delay_constant hy (by linarith : Y u ≤ 11 / 4) ha2]

end Zitter.MassScale
