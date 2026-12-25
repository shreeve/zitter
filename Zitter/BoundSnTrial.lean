/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTrial

/-!
# A certified lower trial for a uniform tin sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Radius of the sphere with rms just above 4.6342 / 386.15. -/
def snA : ℝ := 0.01549328

theorem snA_pos : 0 < snA := by norm_num [snA]

/-- An odd polynomial in x = r / A. Its residual is checked on the
whole interval, so the method of choosing the coefficients is immaterial. -/
def snTrial (x : ℝ) : ℝ :=
  0.1820777 * x - 0.03265955 * x ^ 3 - 0.00184473 * x ^ 5 +
    0.0002664 * x ^ 7 + 0.00000486 * x ^ 9 - 0.0000036 * x ^ 11

def snTrialSlope (x : ℝ) : ℝ :=
  0.1820777 - 3 * 0.03265955 * x ^ 2 - 5 * 0.00184473 * x ^ 4 +
    7 * 0.0002664 * x ^ 6 + 9 * 0.00000486 * x ^ 8 - 11 * 0.0000036 * x ^ 10

theorem sn_trial_deriv (x : ℝ) : HasDerivAt snTrial (snTrialSlope x) x := by
  have d := hasDerivAt_id' x
  refine ((((((d.const_mul 0.1820777).sub ((d.pow 3).const_mul 0.03265955)).sub
    ((d.pow 5).const_mul 0.00184473)).add ((d.pow 7).const_mul 0.0002664)).add
    ((d.pow 9).const_mul 0.00000486)).sub ((d.pow 11).const_mul 0.0000036)).congr_deriv ?_
  simp only [snTrialSlope, Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem sn_trial_test {x : ℝ} (p : 0 < x) (q : x ≤ 1) :
    2 * snTrial x / x + snTrialSlope x ≤
      0.54623328 - 0.18243385 * x ^ 2 +
      (0.57721984 - 0.18243385 * x ^ 2) * snTrial x ^ 2 := by
  have j : 2 * snTrial x / x = 2 * (0.1820777 - 0.03265955 * x ^ 2 -
      0.00184473 * x ^ 4 + 0.0002664 * x ^ 6 + 0.00000486 * x ^ 8 -
      0.0000036 * x ^ 10) := by
    rw [div_eq_iff p.ne', snTrial]
    ring
  rw [j, snTrialSlope, snTrial]
  linarith only [pow_pos p 2, pow_pos p 4, pow_pos p 6, pow_pos p 8, pow_pos p 10,
    pow_pos p 12, pow_pos p 14, pow_le_one₀ p.le q (n := 16), pow_le_one₀ p.le q (n := 18),
    pow_pos p 20, pow_pos p 22, pow_le_one₀ p.le q (n := 24)]

end Zitter.BoundElectron
