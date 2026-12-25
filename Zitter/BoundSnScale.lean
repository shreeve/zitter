/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnFactor

/-!
# Calibrating the largest allowed magnetic reading from the rms radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {z R S B x : ℝ}

theorem shell_energy_scale (hz : 0 < z) (hc : 4 * z ^ 2 < 3) (p : 0 < R) (q : R < S) :
    shellEnergy 1 z S - root z <
      (S / R) ^ (2 * root z) * (shellEnergy 1 z R - root z) := by
  let μ := singleShell z R.toNNReal
  have e := single_total hz.le R.toNNReal
  have d : μ (Ioi 0) ≠ 0 := by
    have i : R.toNNReal ∈ Ioi (0 : ℝ≥0) := Real.toNNReal_pos.mpr p
    simp [μ, singleShell, Measure.dirac_apply' _ measurableSet_Ioi, i, hz]
  have a : 1 < S / R := (one_lt_div p).mpr q
  have b : dilate μ (S / R) = singleShell z S.toNNReal := by
    have j : (S / R).toNNReal * R.toNNReal = S.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans a.le),
        Real.coe_toNNReal _ p.le, Real.coe_toNNReal _ (p.trans q).le,
        div_mul_cancel₀ _ p.ne']
    unfold μ
    rw [dilate, singleShell, Measure.map_smul _ (by fun_prop),
      Measure.map_dirac' (by fun_prop), j, singleShell]
  have t := (radius_scaling μ one_pos (by rwa [e]) (by rwa [e]) d a).2.2
  rw [b, finiteShift, finiteShift, single_total hz.le, e, div_one, div_one] at t
  exact t

theorem sn_expansion (hz : z ∈ Icc 0.3648676 0.3648677) (hx : 1 < x) :
    x ^ (2 * root z) ≤ x * (1 + 0.86212 * (x - 1)) := by
  have p := (tin_window hz).2.1
  have n := one_pos.trans hx
  have i := rpow_one_add_le_one_add_mul_self (show -1 ≤ x - 1 by linarith)
      (show (0 : ℝ) ≤ 0.86212 by norm_num) (by norm_num)
  rw [show 1 + (x - 1) = x by ring] at i
  refine (Real.rpow_le_rpow_of_exponent_le hx.le (show
    2 * root z ≤ 1 + 0.86212 by linarith only [p])).trans ?_
  rw [Real.rpow_add n, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left i n.le

/-- An upper envelope in the tin region. Radii are in reduced Compton
lengths. The number 0.0000038125 is proved by the trace calculation. -/
theorem sn_envelope (hz : z ∈ Icc 0.3648676 0.3648677) (hB : B ≠ 0)
    (p : snR < R) (q : R ≤ 0.01204) :
    shellG 1 z B R - diracG z <
      3.8071 * (R / snR * (1 + 0.86212 * (R / snR - 1)) * 0.0000038125) := by
  have x := (one_lt_div snR_pos).mpr p
  have y : R / snR ≤ 1.004 := by
    rw [div_le_iff₀ snR_pos, snR]
    linarith only [q]
  have h : 0 < z := by linarith only [hz.1]
  have c : 4 * z ^ 2 < 3 := by
    linarith only [pow_le_pow_left₀ h.le hz.2 2]
  have j := shell_energy_scale h c snR_pos p
  have t := (shell_fit one_pos h (by linarith only [hz.2]) snR).floor
  rw [one_mul] at t
  have u := j.trans_le (mul_le_mul (sn_expansion hz x) (sn_energy_cap hz)
    (sub_nonneg.mpr t) (mul_nonneg (one_pos.trans x).le
      (by linarith only [x])))
  refine (sn_shell_factor hz hB p.le q ?_).trans_lt (mul_lt_mul_of_pos_left u (by norm_num))
  linarith only [u, y, pow_le_pow_left₀ (one_pos.trans x).le y 2]

end Zitter.BoundElectron
