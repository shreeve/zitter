/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FamilySpread

/-!
# A two-ratio comparison window without exact Koide alignment

Use electron units for both masses, so v² is the muon ratio and w²
the tau ratio. The limits deliberately include the reference measurements
and the corresponding Koide arc. They are hypotheses, not a confidence set.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {v w : ℝ}

/-- Outward bounds using only the two ratio intervals. -/
theorem spread_window (hv : 1 < v) (hl : 206.76825 ≤ v ^ 2) (hu : v ^ 2 ≤ 206.76831)
    (hl' : 58.9676 ≤ w) (hu' : w ≤ 58.9708) :
    let δ := 6 * (v + v * w + w) / (1 + v + w) ^ 2 - 1
    let X := 12 * (v * w) / (1 + v + w) ^ 3
    (-0.000011) ≤ δ ∧ δ ≤ 0.000024 ∧ 0.024756 ≤ X ∧ X ≤ 0.024762 := by
  have hp : 0 < v := by linarith
  have l : 14.37943844 ≤ v := (sq_le_sq₀ (by norm_num) hp.le).mp (by linarith only [hl])
  have u : v ≤ 14.37944054 := (sq_le_sq₀ hp.le (by norm_num)).mp (by linarith only [hu])
  have h : 0 < 1 + v + w := by linarith
  have s : 74.347 ≤ 1 + v + w := by linarith
  have q := pow_le_pow_left₀ (by norm_num) s 2
  have a : 28.20871892 ≤ w - 2 * v - 2 := by linarith
  have b : w - 2 * v - 2 ≤ 28.21192312 := by linarith
  have m := pow_le_pow_left₀ (by norm_num) a 2
  have n := pow_le_pow_left₀ (by linarith : 0 ≤ w - 2 * v - 2) b 2
  dsimp only
  refine ⟨(le_sub_iff_add_le.mpr ((le_div_iff₀ (by positivity)).mpr ?_)),
    sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr ?_),
    (le_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [l, hl, n, q]
  · linarith only [u, hu, m, q]
  · have r : 1 + v + w ≤ 1 + 14.37944054 + 58.9708 := by linarith
    linarith only [pow_le_pow_left₀ h.le r 3,
      mul_le_mul l hl' (by norm_num) hp.le]
  have r : 1 + 14.37943844 + 58.9676 ≤ 1 + v + w := by linarith
  linarith only [pow_le_pow_left₀ (by norm_num) r 3,
    mul_le_mul u hu' (by linarith) (by norm_num)]

end Zitter.Spectroscopy
