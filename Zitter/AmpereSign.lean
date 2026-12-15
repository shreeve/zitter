/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussianLimits
import Zitter.GaussianAmpere
import Zitter.MeanFlux

/-!
# The sign of an integrable magnetostatic source

If div curl V = c J in components and c ≥ 0, a bounded V
and integrable divergence-free J have nonpositive integrated
pairing. When J = S V with S positive, this rules out every
nonzero V. There is no condition on div V.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}
variable {V J : Fin 3 → Space → ℝ}
variable {c : ℝ}

/-- The correlation can only decrease as the Gaussian narrows
when the Maxwell coefficient has this sign. -/
theorem ampere_correlation_antitone
    (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (pos : 0 ≤ c) :
    AntitoneOn (fun a => ∑ j, gaussianIntegral (spatialCorrelation (J j) (V j)) a)
      (Ioi 0) := by
  let P (a : ℝ) := ∑ j, gaussianIntegral (spatialCorrelation (J j) (V j)) a
  have h (j) := spatialCorrelation_bounded (hi j) (hV j).continuous (hB j)
  have d (a : ℝ) (ha : 0 < a) : HasDerivAt P
      (-1/2 * ∑ j, ∫ z, spatialLaplacian (spatialGaussian (a ^ 2)) z *
        spatialCorrelation (J j) (V j) z) a := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun j _ => gaussianIntegral_derivative (h j).1 (h j).2 ha
  have hd : DifferentiableOn ℝ P (Ioi 0) :=
    fun x hx => (d x hx).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hd.continuousOn (hd.mono interior_subset)
  intro x hx
  have px : 0 < x := interior_subset hx
  rw [(d x px).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (ampere_gaussian_nonneg hV hB hJ hi div amp pos (pow_pos px 2))

/-- Sign of the total current-field pairing. Neither the gradient
of V nor its curl is assumed integrable, square-integrable or small
near infinity. -/
theorem ampere_pairing_nonpos
    (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (pos : 0 ≤ c) :
    ∑ j, (∫ x, J j x * V j x) ≤ 0 := by
  let P (a : ℝ) := ∑ j, gaussianIntegral (spatialCorrelation (J j) (V j)) a
  have m : AntitoneOn P (Ioi 0) := ampere_correlation_antitone hV hB hJ hi div amp pos
  have u (j) := spatialCorrelation_bounded (hi j) (hV j).continuous (hB j)
  have low : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have a := tendsto_finsetSum Finset.univ fun j _ =>
      gaussian_coarse_limit (hi j) (mean_flux_zero hJ hi div j) (hV j).continuous (hB j)
    simpa only [Finset.sum_const_zero] using a
  have p (a : ℝ) (ha : 0 < a) : P a ≤ 0 := by
    apply ge_of_tendsto low
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
      with b hb hba
    exact m hb ha (le_of_lt hba)
  have high := tendsto_finsetSum Finset.univ fun j _ =>
    gaussian_fine_limit (u j).1 (u j).2
  have v := le_of_tendsto high (eventually_gt_atTop (0:ℝ) |>.mono fun a ha => p a ha)
  simp only [spatialCorrelation,add_zero,← Finset.mul_sum] at v
  exact nonpos_of_mul_nonpos_right v (spatialGaussian_integral_pos one_pos)

end Zitter.SelfField
