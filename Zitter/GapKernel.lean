/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapVolterra

/-!
# The temporary lower bound on the denominator

The regularized driver is globally Lipschitz at every nonnegative
squared momentum. The estimate on its size will show that our solution
never encounters the modified part of the function.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {d t a : ℝ}

private theorem divided_diff (hd : 0 < d) (ht : 0 ≤ t) (u v : ℝ)
    (huv : |u| ≤ |v|) :
    |u / max (t + u ^ 2) d - v / max (t + v ^ 2) d| ≤ (3 / d) * |u - v| := by
  let A := max (t + u ^ 2) d
  let B := max (t + v ^ 2) d
  have hA : d ≤ A := le_max_right _ _
  have hB : d ≤ B := le_max_right _ _
  have pa := hd.trans_le hA
  have pb := hd.trans_le hB
  have hs : |u| * |v + u| ≤ 2 * B := by
    have he : v ^ 2 ≤ B := le_trans (by linarith : v ^ 2 ≤ t + v ^ 2) (le_max_left _ _)
    calc
      _ ≤ |v| * (|v| + |v|) := by
        apply mul_le_mul huv _ (abs_nonneg _) (abs_nonneg _)
        exact (abs_add_le ..).trans (by gcongr)
      _ = 2 * v ^ 2 := by rw [← two_mul, mul_left_comm, abs_mul_abs_self]; ring
      _ ≤ _ := by linarith
  have hh : |B - A| ≤ |u - v| * |v + u| := by
    have e := abs_max_sub_max_le_abs (t + v ^ 2) (t + u ^ 2) d
    rw [add_sub_add_left_eq_sub, sq_sub_sq, abs_mul, abs_sub_comm v u, mul_comm] at e
    exact e
  calc
    _ = |(u - v) / B + u * (B - A) / (A * B)| := by
      change |u / A - v / B| = _
      congr 1
      field_simp
      ring
    _ ≤ |(u - v) / B| + |u * (B - A) / (A * B)| := abs_add_le _ _
    _ ≤ |u - v| / d + 2 * |u - v| / d := by
      rw [abs_div, abs_div, abs_of_pos pb, abs_of_pos (mul_pos pa pb), abs_mul]
      apply add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd hB)
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ |u| * (|u - v| * |v + u|) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
        _ = |u - v| * (|u| * |v + u|) := by ring
        _ ≤ |u - v| * (2 * B) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = 2 * |u - v| / d * (d * B) := by field_simp
        _ ≤ _ := by gcongr
    _ = _ := by ring

theorem gap_driver_bound (hd : 0 < d) (ha : 0 < a) (ht : 0 ≤ t) (u v : ℝ) :
    |(-a) * u / max (t + u ^ 2) d - -a * v / max (t + v ^ 2) d| ≤ 6 * a / d / 2 * |u - v| := by
  have h : |u / max (t + u ^ 2) d - v / max (t + v ^ 2) d| ≤ (3 / d) * |u - v| := by
    rcases le_total |u| |v| with e | e
    · exact divided_diff hd ht u v e
    · rw [abs_sub_comm, abs_sub_comm u v]
      exact divided_diff hd ht v u e
  rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_neg, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (by ring)

theorem gap_driver_size (hd : 0 < d) (ha : 0 < a) (ht : 0 ≤ t) (u : ℝ) :
    |(-a) * u / max (t + u ^ 2) (d ^ 2)| ≤ a / d := by
  have e : 0 < max (t + u ^ 2) (d ^ 2) := by positivity
  rw [abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos e, div_le_div_iff₀ e hd, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  nlinarith [le_max_left (t + u ^ 2) (d ^ 2), le_max_right (t + u ^ 2) (d ^ 2),
    sq_nonneg (|u| - d), sq_abs u]

end Zitter.MassScale
