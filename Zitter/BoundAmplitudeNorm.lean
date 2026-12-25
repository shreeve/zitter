/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAmplitude

/-!
# Normalizing the Coulomb comparison and controlling its transverse component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r n : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem sn_slow_mass (hz : z ∈ Icc 0.3648676 0.3648677) :
    radialMass 0.9995 z ≤ 4.37 := by
  obtain ⟨l, j, _⟩ := tin_window hz
  have p : 0 < z := by linarith only [hz.1]
  have u : z < 1 := by linarith only [hz.2]
  have i : radialMass 0.9995 z = (1 / 0.9995 : ℝ) ^ (2 * root z + 1) * radialMass 1 z := by
    unfold radialMass
    rw [← mul_assoc ((1 / 0.9995 : ℝ) ^ (2 * root z + 1)),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 0.9995) (by positivity),
      show (1 / 0.9995 : ℝ) * (1 / (2 * (1 * z))) = 1 / (2 * (0.9995 * z)) by field_simp]
  rw [i]
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 / 0.9995)
    (show 2 * root z + 1 ≤ ((3 : ℕ) : ℝ) by norm_num; linarith)
  rw [rpow_natCast] at h
  exact (mul_le_mul h (tin_mass l j hz.1) (radialMass_pos one_pos p u).le
    (by positivity)).trans (by norm_num)

theorem Fits.frame_sq (f : Fits 1 z V a) (hr : 0 < r) :
    let D := density a.P a.Q r
    let A := 1 + ratio z ^ 2
    A * ((1 + root z / 2) * D - (1 / 2) * balance a.P a.Q r) ≤
      parallelPart z a.P a.Q r ^ 2 ∧ parallelPart z a.P a.Q r ^ 2 ≤ A * D := by
  have k := ratio_balance f.charge f.subcritical
  have w := mul_nonneg (f.lower _ hr).1 (f.frame_pos hr).2
  unfold tilt at w
  dsimp only [parallelPart, density, balance]
  constructor
  · linarith only [w, congrArg (· * (a.P r ^ 2 + a.Q r ^ 2)) k]
  linarith only [sq_nonneg (ratio z * a.P r - a.Q r)]

theorem Fits.sn_normalize (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (b : betaMean a.P a.Q - root z ≤ 0.0000111) :
    (1 + ratio z ^ 2) * 0.999994 * weight a.P a.Q ≤ amplitude 1 z a 5 ^ 2 * 4.37 := by
  let F := fun r => (1 + root z / 2) * density a.P a.Q r - (1 / 2) * balance a.P a.Q r
  have i := f.localized.norm.integrable.const_mul (1 + root z / 2)
  have j := (f.radial.balance_int f.localized).integrable.const_mul (1 / 2)
  have t : IntegrableOn F (Ioi 0) := i.sub j
  have h := ground_sq_int (by norm_num : (0 : ℝ) < 0.9995) f.charge f.subcritical
  have k : (∫ r in Ioi (0 : ℝ), (1 + ratio z ^ 2) * F r) ≤
      ∫ r in Ioi (0 : ℝ), amplitude 1 z a 5 ^ 2 * ground 0.9995 z r ^ 2 := by
    refine setIntegral_mono_on (t.integrable.const_mul _) (h.1.integrable.const_mul _)
      measurableSet_Ioi ?_
    intro r hr
    rw [← mul_pow]
    exact (f.frame_sq hr).1.trans (pow_le_pow_left₀ (f.frame_pos hr).1.le
      (f.sn_envelope_all hz e hr) _)
  rw [integral_const_mul, integral_const_mul, h.2] at k
  refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left (sn_slow_mass hz) (sq_nonneg _)))
  unfold F
  rw [integral_sub i j, integral_const_mul, integral_const_mul, ← weight,
    ← f.radial.mean_balance f.regular f.localized, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have w := f.radial.weight_pos f.regular f.localized
  linarith only [mul_le_mul_of_nonneg_right b w.le, w]

end Zitter.BoundElectron
