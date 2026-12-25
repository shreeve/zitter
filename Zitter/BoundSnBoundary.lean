/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnTrial

/-!
# The boundary angle of a filled tin sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.sn_filled_trial (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snA → V r = -(z / (2 * snA) * (3 - (r / snA) ^ 2))) :
    0.14784108 ≤ a.Q snA / a.P snA := by
  let U := fun r => -(z / (2 * snA) * (3 - (r / snA) ^ 2))
  let Y := fun r => snTrial (r / snA)
  let D := fun r => snTrialSlope (r / snA) * (1 / snA)
  have q (r : ℝ) : HasDerivAt Y (D r) r := by
    have l := hasDerivAt_id' r
    exact HasDerivAt.comp r (h := fun x => x / snA) (sn_trial_deriv _) (l.div_const snA)
  have t (r : ℝ) (hr : 0 < r) (l : r ≤ snA) :
      2 * Y r / r + D r ≤ a.E - 1 - U r + (1 + a.E - U r) * Y r ^ 2 := by
    let x := r / snA
    have p : 0 < x := div_pos hr snA_pos
    have h : x ≤ 1 := (div_le_one snA_pos).mpr l
    have j : snA * (2 * Y r / r + D r) = 2 * snTrial x / x + snTrialSlope x := by
      unfold Y D x
      have := snA_pos
      field_simp
    have b : 0.54623328 - 0.18243385 * x ^ 2 ≤ snA * (a.E - 1 - U r) := by
      change _ ≤ snA * (a.E - 1 - -(z / (2 * snA) * (3 - x ^ 2)))
      rw [show snA * (a.E - 1 - -(z / (2 * snA) * (3 - x ^ 2))) =
          snA * (a.E - 1) + z / 2 * (3 - x ^ 2) by
        have := snA_pos
        field_simp
        ring]
      unfold snA
      linarith only [f.floor, (tin_window hz).1, hz.1,
        mul_le_mul_of_nonneg_right hz.2 (sq_nonneg x)]
    have c : 0.57721984 - 0.18243385 * x ^ 2 ≤ snA * (1 + a.E - U r) := by
      unfold snA at b ⊢
      linarith only [b]
    apply le_of_mul_le_mul_left _ snA_pos
    rw [j, mul_add snA, ← mul_assoc snA]
    exact (sn_trial_test p h).trans (add_le_add b
      (mul_le_mul_of_nonneg_right c (sq_nonneg (Y r))))
  have h := f.interior_trial snA_pos (show Continuous U by unfold U; fun_prop) v q t
  exact le_trans (by norm_num [Y, snTrial, snA]) h

theorem Fits.sn_filled_angle (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snA → V r = -(z / (2 * snA) * (3 - (r / snA) ^ 2))) :
    tilt z a.P a.Q snA / parallelPart z a.P a.Q snA ≤ 0.0399888 := by
  have l := f.sn_filled_trial hz v
  have k : ratio z ≤ 0.18894692 := by
    rw [ratio, div_le_iff₀ (by have := root_pos f.charge f.subcritical; positivity)]
    linarith only [hz.2, (tin_window hz).1]
  have p := f.pos _ snA_pos
  have q := f.lower _ snA_pos
  rw [div_le_iff₀ (frame_sign f.charge p q.1 q.2).1, tilt, parallelPart]
  linarith only [(le_div_iff₀ p).mp l, mul_le_mul_of_nonneg_right k p.le,
    mul_le_mul_of_nonneg_right (tin_window hz).2.2.1 q.1, p]

end Zitter.BoundElectron
