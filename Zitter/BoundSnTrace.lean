/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnInner

/-!
# Certified upper trace of the regular interior wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem sn_power (l : 1.8621187 ≤ p) : snR ^ p ≤ 0.00026502135 := by
  have q : snR ^ (1337 / 718 : ℝ) ≤ 0.00026502135 := by
    have d := snR_pos
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (718 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast d.le,
      show (1337 / 718 : ℝ) * (718 : ℕ) = ((1337 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show snR = 150013 / 12500000 by norm_num [snR],
      show (0.00026502135 : ℝ) = 5300427 / 20000000000 by norm_num,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (150013 : ℕ) ^ 1337 * 20000000000 ^ 718 ≤
      5300427 ^ 718 * 12500000 ^ 1337)
  exact (rpow_le_rpow_of_exponent_ge snR_pos (by norm_num [snR])
    (by linarith : 1337 / 718 ≤ p)).trans q

theorem sn_exponential (hz : 0.3648676 ≤ z) : exp (-(2 * (1 * z) * snR)) ≤ 0.9912815 := by
  have v := tin_exp (x := z * snR) (a := 0.7297352 * snR) (u := 1.0087954)
    (by norm_num [snR]) (by norm_num [snR]) (by unfold snR; linarith)
  rw [one_mul, mul_assoc, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  unfold snR at *
  linarith only [v, hz]

theorem Fits.sn_trace_bound (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snR → V r = -(z * snR⁻¹)) :
    tinTrace z a snR ≤ 0.00001706015 := by
  have k := frame_sign f.charge (f.pos _ snR_pos) (f.lower _ snR_pos).1 (f.lower _ snR_pos).2
  rw [tinTrace, ground_sq _ _ snR_pos]
  refine le_trans (mul_le_mul (mul_le_mul (sn_power (tin_window hz).1)
    (sn_exponential hz.1) (exp_pos _).le (by norm_num)) (f.sn_boundary hz v)
    (div_nonneg k.2.1 k.1.le) (by norm_num)) ?_
  norm_num

end Zitter.BoundElectron
