/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundIons

/-!
# An integrable estimate for the exterior probability
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r δ : ℝ} {P Q : ℝ → ℝ}

theorem tilt_speed (hz : 0 < z) (hu : z < 1) (b : Q r ≤ ratio z * P r) :
    (z * density P Q r - flow P Q r) * parallelPart z P Q r ≤
      2 * tilt z P Q r * density P Q r := by
  have a : z * density P Q r - flow P Q r =
      tilt z P Q r * ((1 + root z) * P r - z * Q r) := by
    unfold tilt density flow
    linear_combination -P r ^ 2 * ratio_right z + P r * Q r * ratio_left hz hu
  have e : ((1 + root z) * P r - z * Q r) * parallelPart z P Q r =
      (1 + root z) * P r ^ 2 - (1 - root z) * Q r ^ 2 := by
    unfold parallelPart
    linear_combination P r * Q r * ratio_right z - Q r ^ 2 * ratio_left hz hu
  rw [a, mul_assoc, e, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr b)
  unfold density
  linarith only [mul_nonneg (sub_nonneg.mpr (root_lt_one hz hu).le) (sq_nonneg (P r)),
    mul_nonneg (sub_nonneg.mpr (root_lt_one hz hu).le) (sq_nonneg (Q r)), sq_nonneg (Q r)]

/-- The polynomial comparison functions at two decay rates are controlled
by a constant and a single inverse fourth power. -/
theorem majorant_product {t : ℝ} (ht : 0 < t) (hr : 0 < r) :
    majorant (2 * t) r * majorant t r ≤ 55 + 2 / (t * r) ^ 4 := by
  let y := (t * r)⁻¹
  have a : 0 ≤ (y - 3) ^ 2 * (y ^ 2 + 3 * y + 4) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (2 * y + 3)])
  have e : majorant (2 * t) r = 1 + y + y ^ 2 / 2 := by
    unfold majorant y
    field_simp
  have g : majorant t r = 1 + 2 * y + 2 * y ^ 2 := by
    simp only [majorant, y, div_eq_mul_inv, inv_pow]
  rw [e, g, div_eq_mul_inv 2, ← inv_pow, ← show y = (t * r)⁻¹ from rfl]
  linarith only [a, sq_nonneg (y - 6)]

/-- A rational test function. The correction to the point-charge
expression depends on a bound for (E/m - gamma)/z^2. -/
def exteriorTest (t δ r : ℝ) := majorant (2 * t) r + 8 * δ / (t * r) ^ 3

theorem exterior_deriv {t : ℝ} (ht : 0 < t) (hr : 0 < r) (δ : ℝ) :
    HasDerivAt (exteriorTest t δ)
      (-(2 * t) - (2 / r - 2 * t) * majorant (2 * t) r - 24 * t * δ / (t * r) ^ 4) r := by
  have i := ((hasDerivAt_id' r).const_mul t).pow 3
  refine ((majorant_deriv (by positivity : 0 < 2 * t) hr).add
    ((hasDerivAt_const r (8 * δ)).div i (pow_ne_zero 3 (mul_pos ht hr).ne'))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

end Zitter.BoundElectron
