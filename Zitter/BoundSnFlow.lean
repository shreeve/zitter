/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFilledOverlap

/-!
# An interior current bound for a filled sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r R : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.sn_filled_ratio (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (p : 0 < R) (q : R ≤ 0.016)
    (v : ∀ r, 0 < r → r ≤ R → V r = -(z / (2 * R) * (3 - (r / R) ^ 2)))
    (hr : 0 < r) (u : r ≤ R) :
    a.Q r ≤ (0.19 * (r / R) - 0.036 * (r / R) ^ 3) * a.P r := by
  have h (x : ℝ) (hx : 0 < x) (d : x ≤ R) :
      a.E - 1 - V x + (1 + a.E - V x) * (a.Q x / a.P x) ^ 2 ≤
        3 * (0.19 / R) + 5 * (-0.036 / R ^ 3) * x ^ 2 := by
    have y := div_nonneg (f.lower _ hx).1 (f.pos _ hx).le
    have b := (div_le_iff₀ (f.pos _ hx)).mpr (f.lower _ hx).2
    have j := pow_le_pow_left₀ y (b.trans (tin_window hz).2.2.2) 2
    have t : 0 ≤ 1 + a.E - V x := sub_nonneg.mpr
      (le_trans (f.bounds _ hx).2 (by linarith only [f.energy]))
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left j t)) ?_
    have k : R * (a.E - 1 - V x) ≤ 0.54731 - 0.18 * (x / R) ^ 2 := by
      rw [v x hx d, sub_neg_eq_add, mul_add, ← mul_assoc,
        show R * (z / (2 * R)) = z / 2 by field_simp]
      linarith only [mul_lt_mul_of_pos_left f.bound p, hz.2,
        mul_le_mul_of_nonneg_right hz.1 (sq_nonneg (x / R)), sq_nonneg (x / R)]
    have w : R * (1 + a.E - V x) ≤ 0.58 := by linarith only [k, q, sq_nonneg (x / R)]
    apply le_of_mul_le_mul_left _ p
    rw [show R * (3 * (0.19 / R) + 5 * (-0.036 / R ^ 3) * x ^ 2) =
      0.57 - 0.18 * (x / R) ^ 2 by field_simp; ring]
    linarith only [k, w]
  have j := f.inner_cubic h r hr u
  rw [div_le_iff₀ (f.pos r hr)] at j
  exact j.trans_eq (by rw [div_pow]; ring)

theorem filled_ratio_current {x P Q : ℝ} (hz : z ∈ Icc 0.3648676 0.3648677)
    (p : 0 < P) (q : 0 ≤ Q) (i : 0 < x)
    (u : Q ≤ (0.19 * x - 0.036 * x ^ 3) * P) :
    z * (2 - 49 / 45 * x) * (P ^ 2 + Q ^ 2) ≤ 2 * z * (P ^ 2 - Q ^ 2) - 2 * P * Q := by
  have j : 0 < z := by linarith only [hz.1]
  have l : Q ≤ 0.19 * x * P := by linarith only [u, mul_pos (pow_pos i 3) p]
  have k := pow_le_pow_left₀ q l 2
  have e := mul_le_mul hz.2 k (sq_nonneg _) (by norm_num)
  linarith only [e, mul_le_mul_of_nonneg_right hz.1 (mul_pos i (sq_pos_of_pos p)).le,
    mul_le_mul_of_nonneg_left u p.le, mul_nonneg (mul_pos j i).le (sq_nonneg Q),
    mul_nonneg (mul_pos i (sq_pos_of_pos p)).le (sq_nonneg (x - 0.366)),
    mul_pos i (sq_pos_of_pos p), mul_pos (pow_pos i 2) (sq_pos_of_pos p)]

end Zitter.BoundElectron
