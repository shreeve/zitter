/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendExponent

/-!
# The two longitudinal profiles

Suppress the common transverse integral and the normalization.
The axial component of the spin gives F, whereas number density
gives C F. The stretch C can grow quartically. All the polynomial
moments used below are finite for each fixed positive e.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

/-- Axial spin before normalization and transverse integration. -/
def bendFlux (e L z : ℝ) := exp (-bendExponent e L z)

/-- Corresponding number density. -/
def bendNumber (e L z : ℝ) := bendStretch e L z * bendFlux e L z

theorem bendFlux_pos (e L z : ℝ) : 0 < bendFlux e L z := exp_pos _

theorem bendNumber_pos (e L z : ℝ) : 0 < bendNumber e L z :=
  mul_pos (bendStretch_pos _ _ _) (bendFlux_pos _ _ _)

theorem bendFlux_even (e L z : ℝ) : bendFlux e L (-z) = bendFlux e L z := by
  rw [bendFlux, bendFlux, bendExponent_even]

theorem bendNumber_even (e L z : ℝ) : bendNumber e L (-z) = bendNumber e L z := by
  rw [bendNumber, bendNumber, bendFlux_even, bendStretch_even]

theorem bendProfiles_examples :
    bendFlux 1 1 0 = 1 ∧ bendNumber 1 1 0 = 1 ∧
      bendNumber 1 1 2 = 2 * bendFlux 1 1 2 ∧ bendFlux 1 1 2 < bendNumber 1 1 2 := by
  have a : bendFlux 1 1 0 = 1 := by norm_num [bendFlux, bendExponent, bendCore_at_zero]
  simp only [bendNumber, bendGeometry_examples.1, bendGeometry_examples.2.1, a]
  exact ⟨trivial, one_mul _, trivial, by linarith [bendFlux_pos 1 1 2]⟩

theorem bendFlux_continuous (he : 0 < e) (L : ℝ) : Continuous (bendFlux e L) :=
  (bendExponent_smooth he L).continuous.neg.rexp

theorem bendNumber_continuous (he : 0 < e) (L : ℝ) : Continuous (bendNumber e L) :=
  (bendStretch_smooth e L).continuous.mul (bendFlux_continuous he L)

theorem bendFlux_derivative (he : 0 < e) (hL : e ≤ L) (z : ℝ) :
    HasDerivAt (bendFlux e L) (-(bendSign e z * bendNumber e L z)) z := by
  convert (bendExponent_derivative he hL z).neg.exp using 1
  · rfl
  simp only [Pi.neg_apply, bendNumber, bendFlux]
  ring

theorem bendFlux_bound (he : 0 < e) (L z : ℝ) :
    bendFlux e L z ≤ exp (2 * e) * exp (-z) := by
  have a := (abs_le.mp (bendCore_bound he z)).1
  have b : 0 ≤ (max (z - L) 0 ^ 5 + max (-z - L) 0 ^ 5) / (5 * e ^ 6) := by positivity
  rw [bendFlux, ← exp_add, exp_le_exp, bendExponent]
  linarith [le_abs_self z]

theorem bendFlux_shift (e z : ℝ) : Continuous (fun L => bendFlux e L z) := by
  unfold bendFlux bendExponent
  fun_prop

theorem bendFlux_mono (e z : ℝ) : Monotone (fun L => bendFlux e L z) := by
  intro L R h
  simp only [bendFlux, exp_le_exp, neg_le_neg_iff, bendExponent, add_le_add_iff_left]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _)
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _)

theorem axis_exp_integrable (n : ℕ) :
    IntegrableOn (fun z : ℝ => z ^ n * exp (-z)) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := n)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos

theorem bendFlux_moment (he : 0 < e) (L : ℝ) (n : ℕ) :
    IntegrableOn (fun z => z ^ n * bendFlux e L z) (Ioi 0) := by
  have w := (axis_exp_integrable n).const_mul (exp (2 * e))
  apply w.mono' ((continuous_id.pow n).mul (bendFlux_continuous he L)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have p : 0 < z := hz
  have b := bendFlux_pos e L z
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ n * bendFlux e L z)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bendFlux_bound he L z) (by positivity)

theorem bendNumber_moment (he : 0 < e) (hL : 0 ≤ L) (n : ℕ) :
    IntegrableOn (fun z => z ^ n * bendNumber e L z) (Ioi 0) := by
  have w := (bendFlux_moment he L n).add ((bendFlux_moment he L (n + 4)).div_const (e ^ 6))
  apply w.mono' ((continuous_id.pow n).mul (bendNumber_continuous he L)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have p : 0 < z := hz
  have b := bendNumber_pos e L z
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ n * bendNumber e L z)]
  change _ ≤ z ^ n * bendFlux e L z + z ^ (n + 4) * bendFlux e L z / e ^ 6
  rw [bendNumber, bendStretch_right hL p.le, pow_add]
  have d : max (z - L) 0 ^ 4 ≤ z ^ 4 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hL) p.le) _
  calc
    _ ≤ z ^ n * ((1 + z ^ 4 / e ^ 6) * bendFlux e L z) := by
      have := bendFlux_pos e L z
      gcongr
    _ = _ := by ring

theorem bendFlux_decay (he : 0 < e) (L : ℝ) (n : ℕ) :
    Tendsto (fun z => z ^ n * bendFlux e L z) atTop (𝓝 0) := by
  have u := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (exp (2 * e))
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with z hz
    exact mul_nonneg (pow_nonneg hz.le n) (bendFlux_pos _ _ _).le
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bendFlux_bound he L z) (by positivity)

end Zitter.SelfField
