/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StaticExpansion
import Zitter.MeanFlux

/-!
# Spatial rigidity in the focusing case

A uniform flow carrying a positive integrable stationary density
cannot move. The argument needs only integrability of the spatial
current, with no moment or decay assumption.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f d S : Space → ℝ} {V J : Fin 3 → Space → ℝ} {x : Space} {c : ℝ}

/-- The focusing sign forces uniform velocity. The conserved
integrable current then has zero mean and vanishes everywhere. -/
theorem static_focusing
    (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (gauss : ∀ y, spatialLaplacian f y = c * (S y * f y))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * (S y * V j y))
    (hS : ∀ y, 0 < S y) (sign : c ≤ 0)
    (hJ : ∀ i, ContDiff ℝ 1 (fun z => S z * V i z))
    (hi : ∀ i, Integrable (fun z => S z * V i z))
    (div : ∀ y, ∑ i, pd (fun z => S z * V i z) i y = 0) :
    c = 0 ∧ ∀ j x, V j x = 0 := by
  have a := static_no_expansion hf hV unit gauss amp hS sign hJ hi div
  refine ⟨(a 0).1, fun j x => ?_⟩
  have d (y : Space) : fderiv ℝ (V j) y = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [expand_fderiv]
    simp only [(a y).2,mul_zero,Finset.sum_const_zero,zero_apply]
  have u (y) : V j y = V j x :=
    is_const_of_fderiv_eq_zero ((hV j).differentiable (by decide)) d y x
  have int := (hi j).mul_const (V j x)
  have cn := (hJ j).continuous.mul (continuous_const (y := V j x))
  have pos (y) : 0 ≤ S y * V j y * V j x := by
    rw [u y,mul_assoc,← sq]
    exact mul_nonneg (hS y).le (sq_nonneg _)
  by_contra hx
  have p := integral_pos_of_integrable_nonneg_ne_zero (x := x) cn int pos
    (mul_ne_zero (mul_ne_zero (hS x).ne' hx) hx)
  simp only [Pi.mul_apply] at p
  rw [integral_mul_const,mean_flux_zero hJ hi div,zero_mul] at p
  exact lt_irrefl _ p

end Zitter.SelfField
