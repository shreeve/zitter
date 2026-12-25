/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAmplitudeInner

/-!
# A lower bound on the electron probability density for tin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r n : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem sn_inner_numbers (hz : z ∈ Icc 0.3648676 0.3648677) :
    tinAux (2 * root z) 0.025 ≤ 474 ∧ 0.00102 ≤ ground 1 z 0.025 ^ 2 := by
  obtain ⟨l, j, _⟩ := tin_window hz
  have i : (0 : ℝ) < 0.025 := by norm_num
  have q : (0.00103955 : ℝ) ≤ 0.025 ^ (54 / 29 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (29 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast i.le,
      show (54 / 29 : ℝ) * (29 : ℕ) = ((54 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  have t := tin_power_floor (K := 4) i (by norm_num) l j (by norm_num)
  have a := mul_le_mul q t (by norm_num) (by positivity)
  rw [← Real.rpow_add i, add_sub_cancel] at a
  have b : 0.0010393 ≤ (0.025 : ℝ) ^ (2 * root z) := le_trans (by norm_num) a
  constructor
  · rw [tinAux, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [b]
  rw [ground_sq 1 z i]
  have w := exp_pos (-(2 * (1 * z) * 0.025))
  have d := add_one_le_exp (-(2 * (1 * z) * 0.025))
  linarith only [d, hz.2, mul_le_mul_of_nonneg_right b w.le]

theorem Fits.sn_inner_law (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (b : betaMean a.P a.Q - root z ≤ 0.0000111) :
    0.356 ≤ radialLaw a.P a.Q 0.025 / 0.025 ^ 2 := by
  have i : (0 : ℝ) < 0.025 := by norm_num
  have w := f.radial.weight_pos f.regular f.localized
  obtain ⟨j, l⟩ := sn_inner_numbers hz
  have k := f.amplitude_pos 1 (by norm_num : (0 : ℝ) < 5)
  have t : 0.977 * amplitude 1 z a 5 ≤ amplitude 1 z a 0.025 :=
    (mul_le_mul_of_nonneg_right (by linarith only [j]) k.le).trans
      (f.sn_interior hz e i (by norm_num))
  have u := (le_div_iff₀ (ground_pos 1 z i)).mp t
  have h := (pow_le_pow_left₀ (mul_nonneg (by positivity) (ground_pos 1 z i).le)
    u 2).trans (f.frame_sq i).2
  have d : 0 < 1 + ratio z ^ 2 := by positivity
  rw [radialLaw, le_div_iff₀ (by norm_num), le_div_iff₀ w]
  apply le_of_mul_le_mul_left _ d
  linarith only [h, mul_le_mul_of_nonneg_left l (sq_nonneg (amplitude 1 z a 5)),
    f.sn_normalize hz e b, mul_pos d w]

end Zitter.BoundElectron
