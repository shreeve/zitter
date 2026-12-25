/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDMoment

/-!
# The 3d spinor estimate in terms of electric moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem d_polynomial (hb : b ∈ Icc 0.228 0.23) (hc : c ∈ Icc 2.48 2.49)
    (hs : s ∈ Icc 0.061 0.062) (hu : u ≤ 0.184) (hr : 0 < r) :
    (r + b) ^ 2 + (1 + u / r) * (s * r - c) ^ 2 ≤
      1.141 / r + 6.2 + 0.159 * r + 1.004 * r ^ 2 := by
  have x := pow_le_pow_left₀ (add_nonneg hr.le (by linarith only [hb.1]))
    (add_le_add_right hb.2 r) 2
  have y : (s * r - c) ^ 2 ≤ 0.062 ^ 2 * r ^ 2 + 2.49 ^ 2 - 2 * 0.061 * 2.48 * r := by
    linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith only [hs.1] : 0 ≤ s) hs.2 2) (sq_nonneg r),
      pow_le_pow_left₀ (by linarith only [hc.1] : 0 ≤ c) hc.2 2,
      mul_le_mul_of_nonneg_right (mul_le_mul hs.1 hc.1 (by norm_num)
        (by linarith only [hs.1])) hr.le]
  have w := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1 + 0.184 / r)
  refine le_trans (add_le_add x (le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right hu hr.le) 1) (sq_nonneg _)) w)) ?_
  field_simp
  linarith only [sq_nonneg r, hr, pow_pos hr 3]

theorem d_envelope_eq (z : ℝ) (V : ℝ → ℝ) (hr : 0 < r) :
    dEnvelope z V r = (V r - point z r) *
      (0.835 * r ^ (3.5 : ℝ) * (1.141 / r + 6.2 + 0.159 * r + 1.004 * r ^ 2)) := by
  have w (s : ℝ) : rawMoment z V s r = (V r - point z r) * r ^ s := by
    rw [rawMoment, missing, effective, point, Real.rpow_sub_one hr.ne']
    field_simp
    ring
  rw [dEnvelope, w, w, w, w,
    show (2.5 : ℝ) = 3.5 - 1 by norm_num, Real.rpow_sub_one hr.ne',
    show (4.5 : ℝ) = 3.5 + 1 by norm_num, Real.rpow_add_one hr.ne',
    show (5.5 : ℝ) = 3.5 + ↑(2 : ℕ) by norm_num, Real.rpow_add hr, Real.rpow_natCast]
  ring

theorem d_envelope_bound (hg : g ∈ Icc (1.9664 : ℝ) 1.9665) (hv : 0.122 ≤ v)
    (hb : b ∈ Icc 0.228 0.23) (hc : c ∈ Icc 2.48 2.49)
    (hs : s ∈ Icc 0.061 0.062) (hz : z / (1 + e) ≤ 0.184) (he : 0 ≤ z / (1 + e))
    (hr : 0 < r) (w : point z r ≤ V r) :
    (V r - point z r) * (dUpper g v b r ^ 2 +
      (1 + z / r / (1 + e)) * dSmall g v s c r ^ 2) ≤ dEnvelope z V r := by
  rw [d_envelope_eq _ _ hr, dUpper, dSmall, mul_pow, mul_pow, div_right_comm z,
    mul_left_comm (1 + z / (1 + e) / r), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (d_factor_ceiling hg hv hr) (d_polynomial hb hc hs hz hr)
      (by positivity) (by positivity)) (sub_nonneg.mpr w)

end Zitter.BoundElectron
