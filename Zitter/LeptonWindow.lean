/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonProduct

/-!
# The rational endpoint test reaches a genuine spectrum

We work inside the specified comparison window, with Koide's equality
imposed. The constructed ratio need not coincide with the central value
or lie within one reported standard uncertainty.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Set

private theorem left_positive {w : ℝ}
    (h : w = 2 * (1 + 14.37943845) + √(3 * (1 + 4 * 14.37943845 + 14.37943845 ^ 2))) :
    0 ≤ 17489 * 12 * 14.37943845 * w - 433 * (1 + 14.37943845 + w) ^ 3 := by
  have hl : 58.969832428 ≤ w := by
    rw [h, ← sub_le_iff_le_add']
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hu : w ≤ 58.969832429 := by
    rw [h, ← le_sub_iff_add_le']
    apply sqrt_le_iff.mpr
    norm_num
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 14.37943845 + w)
    (add_le_add_right hu (1 + 14.37943845)) 3
  linarith only [hl, he]

private theorem right_negative {w : ℝ}
    (h : w = 2 * (1 + 14.37944050) + √(3 * (1 + 4 * 14.37944050 + 14.37944050 ^ 2))) :
    17489 * 12 * 14.37944050 * w - 433 * (1 + 14.37944050 + w) ^ 3 ≤ 0 := by
  have hl : 58.969840098 ≤ w := by
    rw [h, ← sub_le_iff_le_add']
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hu : w ≤ 58.969840099 := by
    rw [h, ← le_sub_iff_add_le']
    apply sqrt_le_iff.mpr
    norm_num
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 14.37944050 + 58.969840098)
    (add_le_add_right hl (1 + 14.37944050)) 3
  linarith only [hu, he]

/-- Some physically ordered triple obeying both restrictions realizes
the mediant exactly. This witnesses sharpness for the given window. -/
theorem koide_mediant_exists :
    ∃ v w : ℝ, 1 < v ∧ v < w ∧ 3 * (1 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2 ∧
      206.76825 ≤ v ^ 2 ∧ v ^ 2 ≤ 206.76831 ∧
      12 * (v * w) / (1 + v + w) ^ 3 = 433 / 17489 := by
  let W (x : ℝ) := 2 * (1 + x) + √(3 * (1 + 4 * x + x ^ 2))
  let F (x : ℝ) := 17489 * 12 * x * W x - 433 * (1 + x + W x) ^ 3
  obtain ⟨v,⟨l, u⟩, e⟩ := intermediate_value_Icc'
    (show (14.37943845 : ℝ) ≤ 14.37944050 by norm_num)
    (show ContinuousOn F (Icc 14.37943845 14.37944050) by unfold F W; fun_prop)
    (show (0 : ℝ) ∈ Icc (F 14.37944050) (F 14.37943845) from
      ⟨right_negative rfl, left_positive rfl⟩)
  have hv : 1 < v := by linarith
  have hw : v < W v := by unfold W; linarith [sqrt_nonneg (3 * (1 + 4 * v + v ^ 2))]
  refine ⟨v,W v, hv, hw, ?_, ?_, ?_, ?_⟩
  · have h := (koide_heaviest (show (0 : ℝ) < 1 by norm_num) hv.le hw.le).mpr
      (by simp [W])
    simpa using h
  · linarith only [pow_le_pow_left₀ (by norm_num) l 2]
  · linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ v) u 2]
  apply (div_eq_iff (pow_ne_zero 3 (by linarith : 1 + v + W v ≠ 0))).mpr
  unfold F at e
  linarith only [e]

end Zitter.Spectroscopy
