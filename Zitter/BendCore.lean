/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendSign

/-!
# Rounding a two-sided exponential at the origin

The primitive of the rounded sign agrees with the absolute value
up to a constant beyond the transition. Its uniform error is at
most twice the width parameter.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

theorem primitive_derivative {f : ℝ → ℝ} (h : Continuous f) (z : ℝ) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..y, f x) (f z) z :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem primitive_smooth {f : ℝ → ℝ} (h : Continuous f) :
    ContDiff ℝ 1 (fun y => ∫ x in (0:ℝ)..y, f x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (primitive_derivative h z).differentiableAt, ?_⟩
  rw [show deriv (fun y => ∫ x in (0:ℝ)..y, f x) = f from funext fun z =>
    (primitive_derivative h z).deriv]
  exact h

/-- Longitudinal exponent before bending. -/
def bendCore (e z : ℝ) : ℝ := ∫ u in (0:ℝ)..z, bendSign e u

theorem bendCore_even (e z : ℝ) : bendCore e (-z) = bendCore e z := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := z) (bendSign e)
  simp only [neg_zero, bendSign_odd, intervalIntegral.integral_neg] at h
  rw [bendCore, bendCore, intervalIntegral.integral_symm, ← h, neg_neg]

theorem bendCore_at_zero (e : ℝ) : bendCore e 0 = 0 := by simp [bendCore]

theorem bendCore_tail (he : 0 < e) (hz : e ≤ z) :
    bendCore e z = bendCore e e + (z - e) := by
  have c := bendSign_continuous he
  have h : (∫ u in e..z, bendSign e u) = z - e := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      rw [uIcc_of_le hz]
      exact fun _ hu => bendSign_right he hu.1)]
    simp
  rw [bendCore, bendCore, ← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 e) (c.intervalIntegrable e z), h]

theorem bendCore_bound (he : 0 < e) (z : ℝ) : |bendCore e z - abs z| ≤ 2 * e := by
  have b (u : ℝ) : |bendCore e u| ≤ |u| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := bendSign e)
      (a := 0) (b := u) (C := 1) (fun x _ => by rw [Real.norm_eq_abs]; exact bendSign_bound _ _)
    simpa [bendCore] using h
  have even : bendCore e |z| = bendCore e z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, bendCore_even]
  rw [← even]
  rcases le_total e |z| with h|h
  · rw [bendCore_tail he h]
    have p := abs_le.mp (b e)
    rw [abs_of_pos he] at p
    exact abs_le.mpr ⟨by linarith [p.1], by linarith [p.2]⟩
  have p := abs_le.mp (b |z|)
  rw [abs_abs] at p
  exact abs_le.mpr ⟨by linarith [p.1], by linarith [p.2]⟩

theorem bendCore_examples :
    bendCore 1 0 = 0 ∧ bendCore 1 2 = bendCore 1 1 + 1 ∧ bendCore 1 1 < bendCore 1 2 := by
  have h : bendCore 1 2 = bendCore 1 1 + 1 := by
    norm_num [bendCore_tail one_pos (show (1:ℝ) ≤ 2 by norm_num)]
  exact ⟨bendCore_at_zero _, h, by linarith⟩

end Zitter.SelfField
