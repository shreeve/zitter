/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendCore
import Zitter.BendGeometry

/-!
# Two antiderivatives for the prescribed wave

The accumulated transverse shift has derivative T. The axial
exponent has derivative C times the rounded sign, with C the
stretch of the curve. The bend and rounding regions are disjoint.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

/-- Horizontal displacement at height z. -/
def bendShift (e L z : ℝ) := ∫ u in (0:ℝ)..z, bendSlope e L u

/-- The exponent in the axial spin profile. -/
def bendExponent (e L z : ℝ) := bendCore e z +
  (max (z - L) 0 ^ 5 + max (-z - L) 0 ^ 5) / (5 * e ^ 6)

theorem bendShift_derivative (e L z : ℝ) :
    HasDerivAt (bendShift e L) (bendSlope e L z) z :=
  primitive_derivative (bendSlope_smooth e L).continuous z

theorem bendShift_smooth (e L : ℝ) : ContDiff ℝ 1 (bendShift e L) :=
  primitive_smooth (bendSlope_smooth e L).continuous

theorem bendExponent_even (e L z : ℝ) : bendExponent e L (-z) = bendExponent e L z := by
  simp [bendExponent, bendCore_even, add_comm]

theorem bendExponent_right (hL : 0 ≤ L) (hz : 0 ≤ z) (e : ℝ) :
    bendExponent e L z = bendCore e z + max (z - L) 0 ^ 5 / (5 * e ^ 6) := by
  simp [bendExponent, max_eq_right (show -z - L ≤ 0 by linarith)]

theorem bendExponent_center (e : ℝ) (h : |z| ≤ L) : bendExponent e L z = bendCore e z := by
  have p := abs_le.mp h
  simp [bendExponent, max_eq_right (sub_nonpos.mpr p.2),
    max_eq_right (show -z - L ≤ 0 by linarith [p.1])]

theorem bendExponent_smooth (he : 0 < e) (L : ℝ) : ContDiff ℝ 1 (bendExponent e L) := by
  have a : ContDiff ℝ 1 (fun z : ℝ => max (z - L) 0 ^ 5) :=
    (ramp_power_smooth 3).comp (contDiff_id.sub contDiff_const)
  have b : ContDiff ℝ 1 (fun z : ℝ => max (-z - L) 0 ^ 5) :=
    (ramp_power_smooth 3).comp (contDiff_id.neg.sub contDiff_const)
  exact (primitive_smooth (bendSign_continuous he)).add ((a.add b).div_const _)

private theorem bendExponent_deriv_right (he : 0 < e) (hL : e ≤ L) (hz : 0 ≤ z) :
    HasDerivAt (bendExponent e L) (bendStretch e L z * bendSign e z) z := by
  have p : ∀ t, HasDerivAt (fun u : ℝ => max u 0 ^ 5) (5 * max t 0 ^ 4) t :=
    fun t => by simpa [show (3:ℝ) + 2 = 5 by norm_num] using ramp_power_deriv 3 t
  have a := (p _).comp z ((hasDerivAt_id' z).sub_const L)
  have b := (p _).comp z ((hasDerivAt_id' z).neg.sub_const L)
  have h := (primitive_derivative (bendSign_continuous he) z).add
    ((a.add b).div_const (5 * e ^ 6))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  rw [bendStretch_right (he.le.trans hL) hz,
    max_eq_right (show -z - L ≤ 0 by linarith)]
  rcases le_total z L with hl|hl
  · rw [max_eq_right (sub_nonpos.mpr hl)]
    ring
  rw [bendSign_right he (hL.trans hl)]
  ring

theorem bendExponent_derivative (he : 0 < e) (hL : e ≤ L) (z : ℝ) :
    HasDerivAt (bendExponent e L) (bendStretch e L z * bendSign e z) z := by
  rcases le_total 0 z with hz|hz
  · exact bendExponent_deriv_right he hL hz
  have h := (bendExponent_deriv_right he hL (neg_nonneg.mpr hz)).comp z (hasDerivAt_id' z).neg
  simpa [Function.comp_def, bendExponent_even, bendStretch_even, bendSign_odd] using h

theorem bendExponent_examples :
    bendShift 1 1 0 = 0 ∧ deriv (bendShift 1 1) 2 ≠ 0 ∧
      bendExponent 1 1 1 = bendCore 1 1 ∧ bendCore 1 2 < bendExponent 1 1 2 := by
  refine ⟨by simp [bendShift], ?_, bendExponent_center _ (by norm_num), ?_⟩
  · rw [(bendShift_derivative _ _ _).deriv]
    exact bendGeometry_examples.2.2.1
  norm_num [bendExponent]

end Zitter.SelfField
