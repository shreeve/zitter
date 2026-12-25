/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnBoundary

/-!
# Certified upper trace of the filled comparison sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {p z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem sn_filled_power (l : 1.8621187 ≤ p) : snA ^ p ≤ 0.0004264177 := by
  have q : snA ^ (1337 / 718 : ℝ) ≤ 0.0004264177 := by
    have d := snA_pos
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (718 : ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast d.le,
      show (1337 / 718 : ℝ) * (718 : ℕ) = ((1337 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show snA = 96833 / 6250000 by norm_num [snA],
      show (0.0004264177 : ℝ) = 4264177 / 10000000000 by norm_num,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (96833 : ℕ) ^ 1337 * 10000000000 ^ 718 ≤
      4264177 ^ 718 * 6250000 ^ 1337)
  exact (rpow_le_rpow_of_exponent_ge snA_pos (by norm_num [snA])
    (by linarith : 1337 / 718 ≤ p)).trans q

theorem sn_filled_exponential (hz : 0.3648676 ≤ z) : exp (-(2 * (1 * z) * snA)) ≤ 0.9887587 := by
  have v := tin_exp (x := z * snA) (a := 0.7297352 * snA) (u := 1.01136913)
    (by norm_num [snA]) (by norm_num [snA]) (by unfold snA; linarith)
  rw [one_mul, mul_assoc, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  unfold snA at *
  linarith only [v, hz]

theorem Fits.sn_filled_trace (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snA → V r = -(z / (2 * snA) * (3 - (r / snA) ^ 2))) :
    tinTrace z a snA ≤ 0.00001686025 := by
  have k := frame_sign f.charge (f.pos _ snA_pos) (f.lower _ snA_pos).1 (f.lower _ snA_pos).2
  rw [tinTrace, ground_sq _ _ snA_pos]
  refine le_trans (mul_le_mul (mul_le_mul (sn_filled_power (tin_window hz).1)
    (sn_filled_exponential hz.1) (exp_pos _).le (by norm_num)) (f.sn_filled_angle hz v)
    (div_nonneg k.2.1 k.1.le) (by norm_num)) ?_
  norm_num

theorem filled_fit {m R : ℝ} (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hR : 0 < R) :
    Fits m z (shells (filled z R)) (orbital (filled z R) m) := by
  have t := filled_total hz.le hR
  simpa only [t] using orbital_spec (filled z R) hm (by rwa [t]) (by rwa [t])

theorem sn_filled_cap (hz : z ∈ Icc 0.3648676 0.3648677) :
    (orbital (filled z snA) 1).E - root z ≤ 0.00000380551 := by
  have h : 0 < z := by linarith only [hz.1]
  have u : z < 1 := by linarith only [hz.2]
  have f := filled_fit one_pos h u snA_pos
  have t := f.sn_filled_trace hz (fun _ p i => filled_inside h.le p i)
  have j := sn_filled_power (tin_window hz).1
  have w : snA * snA ^ (2 * root z) ≤ 0.000007 :=
    (mul_le_mul_of_nonneg_left j snA_pos.le).trans (by norm_num [snA])
  have v := f.sn_exterior hz snA_pos (by norm_num [snA]) w (le_trans t (by norm_num))
    (fun _ hr => filled_outside h.le snA_pos hr)
  have b : 1018.14 ≤ snAux (2 * root z) snA := by
    rw [snAux, le_div_iff₀ (rpow_pos_of_pos snA_pos _)]
    unfold snA at *
    linarith only [j]
  have n := f.tin_trace snA_pos
  have k := (sn_aux_bound f.charge snA_pos (by norm_num [snA])).1
  let a := orbital (filled z snA) 1
  have c : tinTrace z a snA / (1 + snAux (2 * root z) snA * tinTrace z a snA) ≤
      0.00001657572 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith only [t, mul_le_mul_of_nonneg_right b n]
  linarith only [v, c]

end Zitter.BoundElectron
