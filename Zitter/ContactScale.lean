/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapMatching

/-!
# Sensitivity of the contact interaction

A dimensionless point interaction g changes the boundary to
P(L) = -r L M(L), where (a+g)r = a. In the gauged NJL normalization,
the bare source of the combined system is zero. The B in LadderGap
is then the effective source due to this extra term.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem power_floor {s b : ℝ} (hb : b ∈ Icc (1 / 600) (1 / 500))
    (hs : 1 / 10 ^ 45 ≤ s) : (3 : ℝ) / 4 ≤ s ^ b := by
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hlog : -104 ≤ log s := by
    rw [le_log_iff_exp_le hp, exp_neg]
    apply le_trans _ hs
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (10 : ℝ) ^ 45 ≤ (2.718 : ℝ) ^ 104 := by norm_num
      _ ≤ (exp 1) ^ 104 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 104 := by rw [← exp_natCast_mul]; norm_num
  rw [rpow_def_of_pos hp]
  exact le_trans (by nlinarith [hb.1, hb.2]) (add_one_le_exp (log s * b))

/-- For a hierarchy like electron to Planck, with a weak fixed
gauge interaction, the dimensionless g must lie strictly above the
critical line by less than 3 × 10⁻⁴². All margins are rational. -/
theorem contact_hierarchy {M P : ℝ → ℝ} {L B b u r g : ℝ}
    (h : LadderGap (fun _ => b * (1 - b)) L B M P)
    (hb : b ∈ Icc (1 / 600) (1 / 500)) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) (hr : P L = -r * L * M L)
    (hg : (b * (1 - b) + g) * r = b * (1 - b)) (hs : u / L ∈ Icc (1 / 10 ^ 45) (2 / 10 ^ 45)) :
    g - (1 - b) ^ 2 ∈ Ioo (4 / 10 ^ 46) (3 / 10 ^ 42) := by
  have hb₀ : 0 < b := by linarith [hb.1]
  have hb₁ : b < 1 := by linarith [hb.2]
  obtain ⟨hlo, hhi⟩ := h.slope_window hb₀ hb₁ hm hu he hr
  have hd : b / 2 * (1 / 10 ^ 45) ≤ b - r :=
    le_trans (mul_le_mul_of_nonneg_left hs.1 (by positivity)) hlo
  have hd' : 0 < b - r := lt_of_lt_of_le (by positivity) hd
  have hp := power_floor hb hs.1
  have he' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hp 2) hd'.le
  have hu' : b - r < 4 / 10 ^ 45 := by linarith [he', hs.2]
  have hr' : 1 / 700 < r := by linarith [hb.1]
  have hr₀ : 0 < r := by linarith
  have iden : (g - (1 - b) ^ 2) * r = (1 - b) * (b - r) := by linear_combination hg
  constructor
  · apply lt_of_mul_lt_mul_right _ hr₀.le
    rw [iden]
    have e := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hb₁.le)
    have f := mul_le_mul_of_nonneg_left hb.2 hb₀.le
    linarith
  · apply lt_of_mul_lt_mul_right _ hr₀.le
    rw [iden]
    linarith [mul_pos hb₀ hd']

end Zitter.MassScale
