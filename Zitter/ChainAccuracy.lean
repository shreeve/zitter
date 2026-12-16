/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainMinimax

/-!
# What the Chebyshev factor buys in an integration error model

The relative error allowed at each point can have either sign and
vary independently. This model gives an attained worst-case error.
It makes no assumption about errors of a particular quadrature rule,
and says nothing about errors in locating a threshold or in the masses.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Polynomial

/-- Absolute mass on the inverse-mass interval. -/
def variation (f : ℝ → ℝ) := ∫ v in Icc (0 : ℝ) 1, |f v|

/-- The bound in the model |perturbation| ≤ δ |integrand| is exact.
A signed perturbation need not preserve the inverse moments. -/
theorem worst_error {f : ℝ → ℝ} (i : IntegrableOn f (Icc 0 1)) {δ : ℝ} (hd : 0 ≤ δ) :
    IsGreatest {r : ℝ | ∃ e : ℝ → ℝ, IntegrableOn e (Icc 0 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, |e v| ≤ δ * |f v|) ∧
      r = |∫ v in Icc (0 : ℝ) 1, e v|} (δ * variation f) := by
  rw [variation, ← integral_const_mul]
  have a := i.abs.const_mul δ
  constructor
  · exact ⟨fun v => δ * |f v|, a, fun _ _ => (abs_of_nonneg (by positivity)).le,
      (abs_of_nonneg (integral_nonneg fun _ => by positivity)).symm⟩
  rintro r ⟨e,j,b,rfl⟩
  exact abs_integral_le_integral_abs.trans (integral_mono_ae j.abs a
    (ae_restrict_of_forall_mem measurableSet_Icc b))

/-- Multiplying before integration decreases the worst-case error by
at least the stated factor. No sign or high-moment data are required. -/
theorem variation_reduction {f : ℝ → ℝ} (i : IntegrableOn f (Icc 0 1))
    (sup : ∀ v ≥ 1 / 4, f v = 0) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    amplification n x * variation (fun v => (filterPoly n x).eval v * f v) ≤ variation f := by
  have p := amplification_pos n hx
  rw [variation,variation,← integral_const_mul]
  have a := i.continuousOn_mul (filterPoly n x).continuous.continuousOn isCompact_Icc
  refine integral_mono_ae (a.abs.const_mul _) i.abs ?_
  filter_upwards [Cut.interior_ae] with v hv
  change amplification n x * |(filterPoly n x).eval v * f v| ≤ |f v|
  by_cases l : 1/4 ≤ v
  · simp [sup v l]
  rw [abs_mul,← mul_assoc]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (filter_bound n hx ⟨hv.1.le,(lt_of_not_ge l).le⟩)
    p.le).trans_eq (mul_inv_cancel₀ p.ne')

variable (S : Species) {x α : ℝ}

/-- Ratio of absolute mass to true answer after the polynomial subtraction. -/
def filteredCondition (α : ℝ) (n : ℕ) (x : ℝ) :=
  variation (fun v => (filterPoly n x).eval v * (spectrum S α (n+1) v / (v + 1/x))) /
    |response S α x ^ (n+1)|

theorem gain (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    1 ≤ filteredCondition S α n x ∧
      amplification n x * filteredCondition S α n x ≤ condition S α (n+1) x := by
  have a := abs_pos.mpr (pow_ne_zero (n+1) (response_pos S hα hx).ne')
  rw [filteredCondition,condition,one_le_div a,← mul_div_assoc]
  refine ⟨?_,div_le_div_of_nonneg_right ?_ a.le⟩
  · rw [← filtered_dispersion S α n hx]
    exact abs_integral_le_integral_abs
  exact variation_reduction (Cut.kernel_int (spectral_int S α _) hx)
    (fun v h => by simp [spectral_support S α _ h]) hx n

/-- Six loops at two test momenta. No fitted or rounded constants. -/
theorem fifth_gain (hα : 0 < α) :
    51841 * filteredCondition S α 4 1 ≤ condition S α 5 1 ∧
    3293209612801 * filteredCondition S α 4 (1/100) ≤ condition S α 5 (1/100) := by
  have a := (gain S hα (by norm_num : (0:ℝ) < 1) 4).2
  have b := (gain S hα (by norm_num : (0:ℝ) < 1/100) 4).2
  rw [show amplification 4 1 = 51841 by rw [amplification_four]; norm_num] at a
  rw [show amplification 4 (1/100) = 3293209612801 by rw [amplification_four]; norm_num] at b
  exact ⟨a,b⟩

end Zitter.BubbleChain
