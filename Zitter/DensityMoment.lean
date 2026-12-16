/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DensityUncertainty

/-!
# Three-dimensional position–momentum uncertainty about any center

Use the divergence of x − y against the density. The gradient bound
is the same as in the weighted estimate. Compact densities need not
be normalized, so this works after a cutoff.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Real
variable {ρ d : Space → ℝ}

/-- The factor 3/2 comes from the number of spatial dimensions and
the derivative of the squared amplitude. -/
theorem density_moment (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ)
    (hi : Integrable d) (nn : ∀ x, 0 ≤ ρ x) (nd : ∀ x, 0 ≤ d x)
    (grad : ∀ x, ∑ i, pd ρ i x ^ 2 ≤ 4 * ρ x * d x) (y : Space) :
    3/2 * (∫ x, ρ x) ≤ √(∫ x, radius3 (x - y) ^ 2 * ρ x) * √(∫ x, d x) := by
  let B (i : Fin 3) := fun x : Space => x i - y i
  let g (x : Space) := ∑ i, pd ρ i x * B i x
  have hb (i) : ContDiff ℝ 1 (B i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const
  have div (x) : ∑ i, pd (B i) i x = 3 := by
    have p (i) : pd (B i) i x = 1 := by
      have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
        (x := x)).sub_const (y i)
      unfold pd
      erw [h.fderiv]
      simp
    norm_num [p]
  have ig₁ (i) : Integrable (fun x => pd ρ i x * B i x) :=
    ((continuous_pd hc i).mul (hb i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd cp i).mul_right
  have ig : Integrable g := integrable_finsetSum _ (fun i _ => ig₁ i)
  have e := test_divergence (F := B) (g := fun _ => 3) hb hc cp div
  rw [← integral_finsetSum _ (fun i _ => ig₁ i), integral_mul_const] at e
  change (∫ x, ρ x) * 3 = -(∫ x, g x) at e
  have cm : Continuous (fun x => radius3 (x - y) ^ 2) := by
    simp only [radius3_sq, Pi.sub_apply]
    fun_prop
  have mi : Integrable (fun x => radius3 (x - y)^2 * ρ x) :=
    (cm.mul hc.continuous).integrable_of_hasCompactSupport cp.mul_left
  have mn (x) := mul_nonneg (sq_nonneg (radius3 (x - y))) (nn x)
  have j : (∫ x, g x)^2 ≤ (∫ x, radius3 (x-y)^2 * ρ x) * (∫ x, 4 * d x) := by
    apply integral_sq_of_pointwise mi (hi.const_mul 4) ig mn
      (fun x => mul_nonneg (by norm_num) (nd x))
    intro x
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => pd ρ i x) (fun i => B i x)).trans
    have r : ∑ i, B i x ^ 2 = radius3 (x-y)^2 := (radius3_sq (x-y)).symm
    rw [r]
    linarith only [mul_le_mul_of_nonneg_right (grad x) (sq_nonneg (radius3 (x-y)))]
  rw [integral_const_mul, ← neg_sq, ← e] at j
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (√_), Real.sq_sqrt (integral_nonneg mn), Real.sq_sqrt (integral_nonneg nd)]
  linarith only [j]

end Zitter.SelfField
