/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# The convergent series for the equal-mass vacuum-polarization insertion

Terms are indexed from zero, with k = n + 1. A partial fraction identity
leaves a telescoping sum and twice the Basel series. No numerical integration
or fitted coefficient enters this calculation.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Filter Topology

/-- Coefficient of r^(n+1) in the subtracted polarization in units α/(3π). -/
def coeff (n : ℕ) : ℝ := (1 - 12 / ((n+3 : ℝ)*(n+4))) / (n+1)

/-- Integrated term, including the factor 1/3 from the inner loop. -/
def term (n : ℕ) : ℝ := coeff n / 3 / ((n+2 : ℝ)*(n+3))

theorem coeff_start : coeff 0 = 0 ∧ coeff 1 = 1/5 := by norm_num [coeff]

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  refine div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem term_nonneg (n : ℕ) : 0 ≤ term n :=
  div_nonneg (div_nonneg (coeff_nonneg n) (by norm_num)) (by positivity)

private def tail (n : ℕ) : ℝ :=
  -(1/6)*((n : ℝ)+1)⁻¹ + (3/2)*((n : ℝ)+2)⁻¹ + (2/3)*((n : ℝ)+3)⁻¹
    + 2*(((n : ℝ)+1)⁻¹)^2 + 2*(((n : ℝ)+2)⁻¹)^2

private theorem telescoping (n : ℕ) :
    term n = tail n - tail (n+1) - 2*(1/((n : ℝ)+1)^2) := by
  unfold term coeff tail
  push_cast
  rw [show (n : ℝ)+1+1 = n+2 by ring, show (n : ℝ)+1+2 = n+3 by ring,
    show (n : ℝ)+1+3 = n+4 by ring]
  field_simp
  ring

private theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have t (c : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ)+c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := (((((t 1).const_mul (-(1/6))).add ((t 2).const_mul (3/2))).add
    ((t 3).const_mul (2/3))).add (((t 1).pow 2).const_mul 2)).add (((t 2).pow 2).const_mul 2)
  unfold tail
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h

/-- Exact sum for the equal-mass insertion. -/
theorem series_sum : HasSum term (119/36 - π^2/3) := by
  have h : HasSum (fun n : ℕ => 1/((n : ℝ)+1)^2) (π^2/6) := by
    have t : HasSum (fun n : ℕ => (1 : ℝ)/((n+1 : ℕ) : ℝ)^2) (π^2/6) := by
      rw [hasSum_nat_add_iff 1 (f := fun n : ℕ => (1 : ℝ)/(n : ℝ)^2)]
      simpa using hasSum_zeta_two
    simpa using t
  have lim := (tail_zero.const_sub (tail 0)).sub (h.mul_left 2).tendsto_sum_nat
  rw [show tail 0 = 119/36 by norm_num [tail],
    show (119 : ℝ)/36 - 0 - 2*(π^2/6) = 119/36 - π^2/3 by ring] at lim
  apply (hasSum_iff_tendsto_nat_of_nonneg term_nonneg _).mpr
  refine lim.congr' (Eventually.of_forall (fun n => ?_))
  simp_rw [telescoping]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub', show tail 0 = 119/36 by norm_num [tail]]

end Zitter.ElectronLoop
