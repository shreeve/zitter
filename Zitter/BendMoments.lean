/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendProfiles

/-!
# An exact cancellation at the bend

On the positive half-axis write F for axial spin and G for number.
The derivative identity G = -F' + R has a correction R confined to
the rounded center, independent of where either bend starts.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

/-- Only used on the positive half-axis. -/
def bendCorrection (e z : ℝ) := (1 - bendSign e z) * exp (-bendCore e z)

theorem bendCorrection_zero (he : 0 < e) (hz : e ≤ z) : bendCorrection e z = 0 := by
  rw [bendCorrection, bendSign_right he hz, sub_self, zero_mul]

theorem bendCorrection_examples : bendCorrection 1 0 = 1 ∧ bendCorrection 1 1 = 0 :=
  ⟨by simp [bendCorrection, bendSign_examples.2.1, bendCore_at_zero],
    bendCorrection_zero one_pos le_rfl⟩

theorem bendCorrection_continuous (he : 0 < e) : Continuous (bendCorrection e) :=
  (continuous_const.sub (bendSign_continuous he)).mul
    (primitive_smooth (bendSign_continuous he)).continuous.neg.rexp

theorem bendCorrection_bound (he : 0 < e) (z : ℝ) :
    0 ≤ bendCorrection e z ∧ bendCorrection e z ≤ 2 * exp (2 * e) * exp (-z) := by
  have b := abs_le.mp (bendSign_bound e z)
  rw [bendCorrection, mul_assoc]
  constructor
  · exact mul_nonneg (sub_nonneg.mpr b.2) (exp_pos _).le
  apply mul_le_mul (by linarith [b.1]) _ (exp_pos _).le (by norm_num)
  rw [← exp_add, exp_le_exp]
  linarith [(abs_le.mp (bendCore_bound he z)).1, le_abs_self z]

theorem bendCorrection_moment (he : 0 < e) (n : ℕ) :
    IntegrableOn (fun z => z ^ n * bendCorrection e z) (Ioi 0) := by
  have m := (axis_exp_integrable n).const_mul (2 * exp (2 * e))
  have c : Continuous (fun z => z ^ n * bendCorrection e z) :=
    (continuous_id.pow n).mul (bendCorrection_continuous he)
  apply m.mono' c.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have h := pow_nonneg (show 0 ≤ z from le_of_lt hz) n
  obtain ⟨a,b⟩ := bendCorrection_bound he z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h a), mul_left_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left b h

theorem bendFlux_balance (he : 0 < e) (hL : e ≤ L) (hz : 0 ≤ z) :
    HasDerivAt (bendFlux e L) (bendCorrection e z - bendNumber e L z) z := by
  convert bendFlux_derivative he hL z using 1
  rcases le_total z e with a|a
  · have p : |z| ≤ L := by rw [abs_of_nonneg hz]; exact a.trans hL
    rw [bendNumber, bendFlux, (bend_center e p).1, bendExponent_center e p, bendCorrection]
    ring
  rw [bendCorrection_zero he a, bendSign_right he a]
  ring

/-- The total number is independent of the start of the bends. -/
theorem bend_mass_balance (he : 0 < e) (hL : e ≤ L) :
    (∫ z in Ioi 0, bendNumber e L z) = 1 + ∫ z in Ioi 0, bendCorrection e z := by
  have hl := he.le.trans hL
  have ic : IntegrableOn (bendCorrection e) (Ioi 0) := by
    simpa using bendCorrection_moment he 0
  have ig : IntegrableOn (bendNumber e L) (Ioi 0) := by
    simpa using bendNumber_moment he hl 0
  have t : Tendsto (bendFlux e L) atTop (𝓝 0) := by
    simpa using bendFlux_decay he L 0
  have u := integral_Ioi_of_hasDerivAt_of_tendsto' (f := bendFlux e L)
    (f' := fun z => bendCorrection e z - bendNumber e L z)
    (fun z hz => bendFlux_balance he hL hz) (ic.sub ig) t
  have f : bendFlux e L 0 = 1 := by
    rw [bendFlux, bendExponent_center e (by simpa using hl), bendCore_at_zero, neg_zero, exp_zero]
  rw [integral_sub ic ig, f] at u
  linarith

/-- The second moment loses the quartic factor by integration by parts. -/
theorem bend_width_balance (he : 0 < e) (hL : e ≤ L) :
    (∫ z in Ioi 0, z ^ 2 * bendNumber e L z) =
      2 * (∫ z in Ioi 0, z * bendFlux e L z) +
        ∫ z in Ioi 0, z ^ 2 * bendCorrection e z := by
  have ic := bendCorrection_moment he 2
  have ig := bendNumber_moment he (he.le.trans hL) 2
  have iw : IntegrableOn (fun z => z * bendFlux e L z) (Ioi 0) := by
    simpa using bendFlux_moment he L 1
  have f (z : ℝ) (hz : z ∈ Ici 0) :
      HasDerivAt (fun x => x ^ 2 * bendFlux e L x)
        (2 * (z * bendFlux e L z) + z ^ 2 * bendCorrection e z - z ^ 2 * bendNumber e L z) z := by
    convert (hasDerivAt_pow 2 z).mul (bendFlux_balance he hL hz) using 1
    norm_num
    ring
  have u := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun z => 2 * (z * bendFlux e L z) +
      z ^ 2 * bendCorrection e z - z ^ 2 * bendNumber e L z)
    f (((iw.const_mul 2).add ic).sub ig) (bendFlux_decay he L 2)
  have i : IntegrableOn (fun z => 2 * (z * bendFlux e L z) + z ^ 2 * bendCorrection e z)
      (Ioi 0) := (iw.const_mul 2).add ic
  rw [integral_sub i ig, integral_add (iw.const_mul 2) ic,
    integral_const_mul] at u
  norm_num at u
  linarith

end Zitter.SelfField
