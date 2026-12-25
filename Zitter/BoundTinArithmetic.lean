/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinJoint

/-!
# Interval arithmetic for the tin consistency test
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z p Δ g b y : ℝ}

theorem tin_coupling (l : 0.36485 ≤ z) (u : z ≤ 0.36488) :
    0 < z ∧ 4 * z ^ 2 < 3 ∧ 1.862 ≤ 2 * root z ∧ 2 * root z ≤ 1.8625 := by
  have hz : 0 < z := by linarith
  have hu : z < 1 := by linarith
  have d := root_sq hz hu
  have a := root_pos hz hu
  have j := pow_le_pow_left₀ hz.le u 2
  have i := pow_le_pow_left₀ (by norm_num) l 2
  refine ⟨hz, by linarith, ?_, ?_⟩
  · nlinarith only [j, d, a]
  · nlinarith only [i, d, a]

theorem tin_cap (hz : 0 < z) (u : z ≤ 0.36488) (l : 1.862 ≤ p) (h : p ≤ 1.8625) :
    2 * z ^ 2 * (0.00505 : ℝ) ^ p / Gamma (p + 1) *
      (0.12 / p + 3 * 0.002525 / (p + 1)) ≤ 0.0000005506 := by
  have i := tin_gamma l h
  have j := tin_power l
  have n : 0 < p := by linarith
  calc
    _ ≤ 2 * (0.36488 : ℝ) ^ 2 * 0.000053 / 1.72 *
        (0.12 / 1.862 + 3 * 0.002525 / (1.862 + 1)) := by gcongr
    _ ≤ _ := by norm_num

theorem tin_reading
    (l : 1.862 ≤ 2 * root z) (h : 2 * root z ≤ 1.8625)
    (i : 0.000003782 ≤ Δ) (j : Δ ≤ 0.000003790)
    (ng : diracG z ≤ g)
    (sg : g - diracG z ≤ 4 / 3 * (1 + 2 * root z) * Δ)
    (id : b = inferred g - root z)
    (eq : (1 + 2 * root z + 2 * b) * Δ - b = 2 * y)
    (cap : y - 21 * Δ / (1 - root z) * b + 0.12 * Δ ≤ 0.0000005506) :
    g - diracG z ∈ Ioo 0.00001413 0.00001447 := by
  have d : 0 < Δ := by linarith only [i]
  have n : 0 ≤ b := by
    rw [id, inferred]
    unfold diracG at ng
    linarith only [ng]
  have q : b = 3 / 4 * (g - diracG z) := by rw [id, inferred, diracG]; ring
  have w : 21 * Δ / (1 - root z) ≤ 0.00116 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - root z)]
    linarith only [j, h]
  exact ⟨by linarith only [q, eq, cap, mul_le_mul_of_nonneg_right w n, mul_nonneg n d.le,
            i, mul_le_mul_of_nonneg_right l d.le],
    by linarith only [sg, j, mul_le_mul_of_nonneg_right h d.le]⟩

end Zitter.BoundElectron
