/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnBallFactor
import Zitter.BoundSnScale

/-!
# Scaling the homogeneous comparison sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z R x B : ℝ}

theorem dilate_filled (hz : 0 < z) (p : 0 < R) (q : 0 < x) :
    dilate (filled z R) x = filled z (x * R) := by
  apply shells_injective
  intro r hr
  have v := mem_Ioi.mp hr
  have u := mul_pos q p
  rw [potential_dilate _ q v]
  rcases le_total r (x * R) with t|t
  · rw [filled_inside hz.le v t,
      filled_inside hz.le (div_pos v q) ((div_le_iff₀' q).mpr t)]
    field_simp
  rw [filled_outside hz.le u t, filled_outside hz.le p ((le_div_iff₀' q).mpr t), point, point]
  field_simp

theorem sn_ball_scale (hz : z ∈ Icc 0.3648676 0.3648677) (q : 1 ≤ x) :
    (orbital (filled z (x * snA)) 1).E - root z ≤
      x * (1 + 0.86212 * (x - 1)) * 0.00000380551 := by
  rcases q.eq_or_lt with e|y
  · simpa [← e] using sn_filled_cap hz
  have p := snA_pos
  have h : 0 < z := by linarith only [hz.1]
  have c : 4 * z ^ 2 < 3 := by
    linarith only [pow_le_pow_left₀ h.le hz.2 2]
  have d := second_positive (filled z snA)
    (by rw [(filled_second h.le p).2]; positivity)
  have w := filled_total h.le p
  have i := one_pos.trans y
  have t := (radius_scaling _ one_pos (by rwa [w]) (by rwa [w]) d y).2.2
  rw [dilate_filled h p i, finiteShift, finiteShift, w, filled_total h.le (mul_pos i p),
    div_one, div_one] at t
  have a := (filled_fit one_pos h (by linarith only [hz.2]) p).floor
  rw [one_mul] at a
  exact t.le.trans (mul_le_mul (sn_expansion hz y) (sn_filled_cap hz) (sub_nonneg.mpr a)
    (mul_nonneg i.le (by linarith only [y])))

theorem sn_ball_envelope (hz : z ∈ Icc 0.3648676 0.3648677) (hB : B ≠ 0)
    (p : 1 ≤ x) (q : x ≤ 1.004) :
    magneticG (filled z (x * snA)) B 1 - diracG z ≤
      3.8071 * (x * (1 + 0.86212 * (x - 1)) * 0.00000380551) := by
  have a := sn_ball_scale hz p
  have b := le_mul_of_one_le_left snA_pos.le p
  refine (sn_ball_factor hz hB b (by unfold snA; linarith only [q]) ?_).trans
    (mul_le_mul_of_nonneg_left a (by norm_num))
  linarith only [a, q, pow_le_pow_left₀ (zero_le_one.trans p) q 2]

end Zitter.BoundElectron
