/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDPoint

/-!
# Elementary power and exponential estimates for the 3d trial wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem d_log_large (hr : 0 < r) : log r ≤ 2.41 + r / 30 := by
  have b : log 30 ≤ 3.41 := by
    rw [log_le_iff_le_exp (by norm_num),
      show (3.41 : ℝ) = (3 : ℕ) * 1 + (16 : ℕ) * (0.41 / 16) by norm_num, exp_add,
      exp_natCast_mul, exp_natCast_mul]
    refine le_trans (b := (2.718 : ℝ) ^ 3 * (0.41 / 16 + 1) ^ 16) (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
        (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _) (by norm_num) (by positivity))
  have i := log_le_sub_one_of_pos (by positivity : 0 < r / 30)
  rw [log_div hr.ne' (by norm_num)] at i
  linarith only [i, b]

theorem d_log_small (hr : 0 < r) : log r ≤ r / 1.78 - 0.42 := by
  have b : log 1.78 ≤ 0.58 := by
    rw [log_le_iff_le_exp (by norm_num),
      show (0.58 : ℝ) = (64 : ℕ) * (0.58 / 64) by norm_num, exp_natCast_mul]
    exact le_trans (by norm_num : (1.78 : ℝ) ≤ (0.58 / 64 + 1) ^ 64)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  have i := log_le_sub_one_of_pos (by positivity : 0 < r / 1.78)
  rw [log_div hr.ne' (by norm_num)] at i
  linarith only [i, b]

theorem d_factor_square (g v : ℝ) (hr : 0 < r) :
    coulombFactor g v r ^ 2 = r ^ (2 * g) * exp (-(2 * v) * r) := by
  rw [coulombFactor, two_mul g, Real.rpow_add hr,
    show -(2 * v) * r = -v * r + -v * r by ring, exp_add]
  ring

theorem d_factor_ceiling (hg : g ∈ Icc (1.9664 : ℝ) 1.9665) (hv : 0.122 ≤ v)
    (hr : 0 < r) : coulombFactor g v r ^ 2 ≤ 0.835 * r ^ (3.5 : ℝ) := by
  have b : exp (-0.181) ≤ (0.835 : ℝ) := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have k := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.181 / 32 + 1)
      (add_one_le_exp _) 32
    rw [← exp_natCast_mul, show (32 : ℕ) * (0.181 / 32 : ℝ) = 0.181 by norm_num] at k
    norm_num at k
    linarith only [k]
  rw [d_factor_square g v hr, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr,
    ← exp_add]
  refine le_trans (b := exp (-0.181) * exp (log r * 3.5)) ?_
    (mul_le_mul_of_nonneg_right b (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  have i := mul_le_mul_of_nonneg_right (d_log_small hr) (by
    linarith only [hg.1] : 0 ≤ 2 * g - 3.5)
  rw [show r / 1.78 = 50 / 89 * r by ring] at i
  linarith only [i, hg.1, mul_le_mul_of_nonneg_right hg.2 hr.le,
    mul_le_mul_of_nonneg_right hv hr.le, hr]

theorem d_factor_floor (hg : g ∈ Icc (1.9664 : ℝ) 2) (hv : v ≤ 0.1221)
    (hr : 0 < r) :
    (0.8 * (1.22 - 0.0672 * (2.41 + r / 30))) * r ^ 4 * exp (-0.2442 * r) ≤
      coulombFactor g v r ^ 2 := by
  have t : 0.8 * (1.22 - 0.0672 * (2.41 + r / 30)) ≤ exp (log r * (2 * g - 4)) := by
    have p := mul_le_mul_of_nonneg_right (d_log_large hr)
      (by linarith only [hg.2] : 0 ≤ 4 - 2 * g)
    have q := mul_le_mul_of_nonneg_right (by linarith only [hg.1] : 4 - 2 * g ≤ 0.0672)
      (by positivity : 0 ≤ 2.41 + r / 30)
    have k := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (-0.22) / 16 + 1)
      (add_one_le_exp _) 16
    rw [← exp_natCast_mul, show (16 : ℕ) * ((-0.22) / 16 : ℝ) = -0.22 by norm_num] at k
    let x := log r * (2 * g - 4)
    have u : 1.22 - 0.0672 * (2.41 + r / 30) ≤ exp (x + 0.22) :=
      le_trans (by unfold x; linarith only [p,q]) (add_one_le_exp (x + 0.22))
    have y := mul_le_mul (show (0.8 : ℝ) ≤ exp (-0.22) by norm_num at k; linarith only [k])
      le_rfl (exp_pos (x + 0.22)).le (exp_pos _).le
    rw [← exp_add, show -0.22 + (x + 0.22) = x by ring] at y
    exact (mul_le_mul_of_nonneg_left u (by norm_num : (0 : ℝ) ≤ 0.8)).trans y
  rw [d_factor_square g v hr,
    show 2 * g = (2 * g - 4) + (↑(4 : ℕ) : ℝ) by norm_num,
    Real.rpow_add hr, Real.rpow_natCast, Real.rpow_def_of_pos hr]
  exact mul_le_mul (mul_le_mul_of_nonneg_right t (by positivity))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr.le))
    (exp_pos _).le (by positivity)

end Zitter.BoundElectron
