/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LadderGap

/-!
# A numerical bound with rational margins

A lab-strength ceiling α ≤ 1/137 throughout the band is a scenario.
It is deliberately separate from the measured low-energy value.
The hierarchy L/x ≤ 10^45 covers a Planck cutoff and the electron
test point. Neither number is a prediction of the model.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem source_margin {r : ℝ} (hr : 0 < r) (hu : r ≤ 10 ^ 45) :
    83 / 100 ≤ (1 - 7 / 4000) * (1 / r) ^ (7 / 4000 : ℝ) := by
  have hlog : log r ≤ 104 := by
    apply (log_le_iff_le_exp hr).2
    calc
      r ≤ (10 : ℝ) ^ 45 := hu
      _ ≤ (2.718 : ℝ) ^ 104 := by norm_num
      _ ≤ (exp 1) ^ 104 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 104 := by rw [← exp_natCast_mul]; norm_num
  rw [rpow_def_of_pos (by positivity : 0 < 1 / r), one_div, log_inv]
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ -91 / 5000 + 1)
    (add_one_le_exp (-91 / 5000)) 10
  rw [← exp_natCast_mul] at hh
  calc
    _ ≤ (1 - 7 / 4000 : ℝ) * (-91 / 5000 + 1) ^ 10 := by norm_num
    _ ≤ (1 - 7 / 4000 : ℝ) * exp (↑(10 : ℕ) * (-91 / 5000)) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith)) (by norm_num)

variable {a M P : ℝ → ℝ} {L B b x : ℝ}

/-- The response bound relative to the zero solution expressed as a
minimum source at any point in the positive part of the band. -/
theorem LadderGap.source (h : LadderGap a L B M P) (hb : 0 ≤ b) (hb' : b < 1)
    (ha : ∀ t ∈ Ioo 0 L, a t ∈ Icc 0 (b * (1 - b))) (hx : x ∈ Ioc 0 L) :
    (1 - b) * (x / L) ^ b * |M x| ≤ |B| := by
  have hl := h.cutoff
  have bound := h.response (ladder_zero a hl) hb hb' ha (Ioc_subset_Icc_self hx)
  rw [sub_zero, sub_zero] at bound
  rw [div_rpow hx.1.le hl.le, ← mul_div_assoc, div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm |B|])

/-- A laboratory-strength coefficient throughout a band of at most
10^45 in squared momentum leaves at least 83% of the local magnitude
required at the boundary. This concerns a model mass function. -/
theorem LadderGap.electron_test (h : LadderGap a L B M P)
    (ha : ∀ t ∈ Ioo 0 L, a t ∈ Icc 0 (3 / (4 * π * 137))) (hx : x ∈ Ioc 0 L)
    (hu : L / x ≤ 10 ^ 45) : 83 / 100 * |M x| ≤ |B| := by
  have hl := h.cutoff
  have hp := hx.1
  have hc : 3 / (4 * π * 137) ≤ (7 / 4000 : ℝ) * (1 - 7 / 4000) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_gt_d2]
  have he := source_margin (by positivity) hu
  rw [one_div, inv_div] at he
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
    (h.source (by norm_num) (by norm_num)
      (fun t ht => ⟨(ha t ht).1, (ha t ht).2.trans hc⟩) hx)

end Zitter.MassScale
