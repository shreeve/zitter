/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussianPair
import Zitter.LaplacianCutoff
import Zitter.AmpereTest

/-!
# A nonnegative Gaussian test for the stationary Maxwell field

Use the compact identity at every positive inverse cutoff radius,
then pass to zero. The current need only be integrable and the
field bounded.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}
variable {V J : Fin 3 → Space → ℝ}
variable {c : ℝ}

private theorem kernel_pair_continuous (hi : Integrable f) (hw : Continuous w)
    (hb : ∀ z, ‖w z‖ ≤ 1) (χ : ContDiffBump (0 : Space)) :
    Continuous (fun r : ℝ => ∫ x, f x * (∫ y, (χ (r • (y-x)) * w (y-x)) * f y)) := by
  let U (r : ℝ) (z : Space) := χ (r • z) * w z
  have u (r) : Continuous (U r) := (χ.continuous.comp (continuous_const_smul r)).mul hw
  have b (r z) : ‖U r z‖ ≤ 1 := by
    unfold U
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hb z)).trans ?_
    rw [Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  change Continuous (fun r => ∫ x, f x * (∫ y, U r (y-x) * f y))
  simp only [(spatial_kernel_pair hi (u _) (b _)).2]
  have h := hi.mul_prod hi
  apply continuous_of_dominated (fun r => h.aestronglyMeasurable.mul
    ((u r).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable) _ h.norm
  · filter_upwards with p
    exact continuous_const.mul ((χ.continuous.comp
      (by fun_prop : Continuous fun r : ℝ => r • (p.2-p.1))).mul continuous_const)
  intro r
  filter_upwards with p
  change ‖f p.1 * f p.2 * U r (p.2-p.1)‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (f p.1 * f p.2)) (b r (p.2-p.1))

/-- Remove the cutoff on both sides of the distributional
identity for the spatial Maxwell operator. -/
theorem ampere_gaussian
    (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (ha : 0 < a) :
    ∑ j, ∫ z, spatialLaplacian (spatialGaussian a) z * spatialCorrelation (J j) (V j) z =
      c * ∑ j, ∫ x, J j x * (∫ y, spatialGaussian a (y-x) * J j y) := by
  let χ : ContDiffBump (0 : Space) := ⟨1,2,one_pos,one_lt_two⟩
  let W (r : ℝ) (z : Space) := χ (r • z) * spatialGaussian a z
  let L (r : ℝ) := ∑ j, ∫ z, spatialLaplacian (W r) z * spatialCorrelation (J j) (V j) z
  let R (r : ℝ) := c * ∑ j, ∫ x, J j x * (∫ y, W r (y-x) * J j y)
  have u (j) := spatialCorrelation_bounded (hi j) (hV j).continuous (hB j)
  have l : Continuous L := continuous_finsetSum _ fun j _ =>
    cutoff_laplacian_continuous χ.contDiff χ.hasCompactSupport (spatialGaussian_smooth a)
      (spatialGaussian_integrable ha) (gaussian_derivatives_integrable ha) (u j).1 (u j).2
  have r : Continuous R := (continuous_const (y := c)).mul
    (continuous_finsetSum Finset.univ fun j _ =>
    kernel_pair_continuous (hi j) (spatialGaussian_smooth a).continuous
      (spatialGaussian_norm ha.le) χ)
  have e : L =ᶠ[𝓝[>] (0:ℝ)] R := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have d : ContDiff ℝ 2 (W s) :=
      (χ.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun z : Space => s • z)).mul
        (spatialGaussian_smooth a)
    have h : HasCompactSupport (W s) :=
      (χ.hasCompactSupport.comp_smul (ne_of_gt (show 0 < s from hs))).mul_right
    exact ampere_correlation hV hB hJ hi div amp d h
  have p := tendsto_nhds_unique (l.continuousWithinAt.tendsto.congr' e)
    (r.continuousWithinAt.tendsto)
  have eq : W 0 = spatialGaussian a := by
    funext z
    simp only [W,zero_smul,show χ 0 = 1 from χ.eventuallyEq_one.eq_of_nhds,one_mul]
  simpa only [L,R,eq] using p

theorem ampere_gaussian_nonneg
    (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (pos : 0 ≤ c) (ha : 0 < a) :
    0 ≤ ∑ j, ∫ z, spatialLaplacian (spatialGaussian a) z * spatialCorrelation (J j) (V j) z := by
  rw [ampere_gaussian hV hB hJ hi div amp ha]
  exact mul_nonneg pos (Finset.sum_nonneg fun j _ => gaussian_pair_nonneg ha (hi j))

end Zitter.SelfField
