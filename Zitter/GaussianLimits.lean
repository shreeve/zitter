/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussianScale
import Zitter.SpatialCorrelation

/-!
# The small and large scale endpoints of a spatial correlation

At high resolution the Gaussian integral samples the origin.
At arbitrarily low resolution a zero-mean source gives zero,
even for a bounded field that has no limit at spatial infinity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}

theorem gaussian_fine_limit (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (gaussianIntegral f) atTop (𝓝 ((∫ z, spatialGaussian 1 z) * f 0)) := by
  let F (r : ℝ) (z : Space) := spatialGaussian 1 z * f (r • z)
  have p := (spatialGaussian_smooth 1).continuous
  have i := spatialGaussian_integrable one_pos
  have c : Continuous (fun r => ∫ z, F r z) := by
    refine continuous_of_dominated (fun r =>
      (p.mul (hf.comp (continuous_const_smul r))).aestronglyMeasurable)
      ?_ (i.norm.mul_const C) ?_
    · intro r
      filter_upwards with z
      change ‖spatialGaussian 1 z * f (r • z)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    filter_upwards with z
    exact continuous_const.mul (hf.comp (by fun_prop : Continuous fun r : ℝ => r • z))
  have e := (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simp only [F, zero_smul,integral_mul_const] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (gaussianIntegral_scale _ ha).symm

private theorem translate_overlap (hf : Continuous f) (hi : Integrable f)
    (hp : ∀ z, 0 ≤ f z) :
    Tendsto (fun u => ∫ z, |f (z-u) - f z|) (𝓝 0) (𝓝 0) := by
  let M (u z : Space) := min (f (z-u)) (f z)
  have h (u) : Continuous (M u) := (hf.comp (continuous_id.sub continuous_const)).min hf
  have b (u) : ∀ᵐ z, ‖M u z‖ ≤ f z := by
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_min (hp _) (hp _))]
    exact min_le_right _ _
  have c : Continuous (fun u => ∫ z, M u z) := by
    apply continuous_of_dominated (fun u => (h u).aestronglyMeasurable) b hi
    filter_upwards with z
    exact (hf.comp (continuous_const.sub continuous_id)).min continuous_const
  have e (u : Space) : (∫ z, |f (z-u) - f z|) = (∫ z, f z) + (∫ z, f z) - 2 * ∫ z, M u z := by
    have a (z : Space) : |f (z-u) - f z| = f (z-u) + f z - 2 * M u z := by
      unfold M
      rcases le_total (f (z-u)) (f z) with p|p
      · rw [abs_of_nonpos (sub_nonpos.mpr p),min_eq_left p]; ring
      rw [abs_of_nonneg (sub_nonneg.mpr p),min_eq_right p]; ring
    simp_rw [a]
    have i := hi.mono' (h u).aestronglyMeasurable (b u)
    have v : Integrable (fun z => f (z-u) + f z) := (hi.comp_sub_right u).add hi
    rw [integral_sub v (i.const_mul _),
      integral_add (hi.comp_sub_right u) hi,integral_const_mul,integral_sub_right_eq_self]
  have d : Continuous (fun u => ∫ z, |f (z-u) - f z|) := by
    simp_rw [e]
    exact continuous_const.sub (continuous_const.mul c)
  simpa using d.tendsto 0

private theorem gaussian_translated_difference (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ C)
    (x : Space) :
    Tendsto (fun a : ℝ => (∫ z, spatialGaussian 1 z * g (x + a⁻¹ • z)) -
      (∫ z, spatialGaussian 1 z * g (a⁻¹ • z))) (𝓝[>] 0) (𝓝 0) := by
  let G := spatialGaussian 1
  have i : Integrable G := spatialGaussian_integrable one_pos
  have c : Continuous G := (spatialGaussian_smooth 1).continuous
  have t : Continuous (fun a : ℝ => a • x) := by fun_prop
  have p : Tendsto (fun a : ℝ => a • x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using (t.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have u := (translate_overlap c i (fun y => (spatialGaussian_pos _ _).le)).comp p
  have v := u.mul_const C
  rw [zero_mul] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [self_mem_nhdsWithin] with a ha
  have p : 0 < a := ha
  have d : Continuous (fun z => g (a⁻¹ • z)) := hg.comp (continuous_const_smul _)
  have e : (∫ z, G z * g (x + a⁻¹ • z)) =
      ∫ z, G (z - a • x) * g (a⁻¹ • z) := by
    rw [← integral_add_left_eq_self (fun z => G (z - a • x) * g (a⁻¹ • z)) (a • x)]
    simp only [add_sub_cancel_left, smul_add, inv_smul_smul₀ p.ne']
  have k {f : Space → ℝ} (hf : Integrable f) : Integrable (fun z => f z * g (a⁻¹ • z)) :=
    hf.mul_bdd d.aestronglyMeasurable (Eventually.of_forall fun _ => hb _)
  change ‖(∫ z, G z * g (x + a⁻¹ • z)) - (∫ z, G z * g (a⁻¹ • z))‖ ≤
    (∫ z, |G (z-a • x) - G z|) * C
  rw [e,← integral_sub (k (i.comp_sub_right _)) (k i),← integral_mul_const]
  apply norm_integral_le_of_norm_le (((i.comp_sub_right _).sub i).abs.mul_const C)
  filter_upwards with z
  simp only [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)


/-- A zero-mean input has zero correlation with a field seen
at arbitrarily low resolution. No convergence of the field itself
at spatial infinity is required. -/
theorem gaussian_coarse_limit (hi : Integrable f) (zero : (∫ z, f z) = 0)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (gaussianIntegral (spatialCorrelation f g)) (𝓝[>] 0) (𝓝 0) := by
  let G := spatialGaussian 1
  let F (a : ℝ) (x : Space) := ∫ z, G z * g (x + a⁻¹ • z)
  have ig : Integrable G := spatialGaussian_integrable one_pos
  have k (a : ℝ) (x : Space) : ∀ᵐ z, ‖G z * g (x + a⁻¹ • z)‖ ≤ ‖G z‖ * C := by
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  let B := ∫ z, ‖G z‖ * C
  have b (a x) : ‖F a x‖ ≤ B := norm_integral_le_of_norm_le (ig.norm.mul_const C) (k a x)
  have c (a) : Continuous (F a) := by
    refine continuous_of_dominated (fun x => ig.aestronglyMeasurable.mul
      (hg.comp (by fun_prop : Continuous fun z : Space => x + a⁻¹ • z)).aestronglyMeasurable)
      (k a) (ig.norm.mul_const C) ?_
    filter_upwards with z
    exact continuous_const.mul (hg.comp (continuous_id.add continuous_const))
  have e (a : ℝ) (ha : 0 < a) : gaussianIntegral (spatialCorrelation f g) a =
      ∫ x, f x * (F a x - F a 0) := by
    have p := hi.mul_bdd (c a).aestronglyMeasurable (Eventually.of_forall (b a))
    simp only [mul_sub]
    rw [integral_sub p (hi.mul_const _),integral_mul_const,zero,zero_mul,sub_zero]
    rw [gaussianIntegral_scale _ ha]
    have h : Integrable (fun p : Space × Space => G p.1 * f p.2 * g (p.2+a⁻¹ • p.1))
        (volume.prod volume) :=
      (ig.mul_prod hi).mul_bdd (hg.comp (by fun_prop :
        Continuous fun p : Space × Space => p.2+a⁻¹ • p.1)).aestronglyMeasurable
          (Eventually.of_forall fun _ => hb _)
    have u := integral_integral_swap (f := fun z x => G z * f x * g (x+a⁻¹ • z)) h
    have l (x) : (∫ z, G z * f x * g (x+a⁻¹ • z)) = f x * F a x := by
      unfold F
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
    simp only [l] at u
    simpa only [spatialCorrelation,mul_assoc,integral_const_mul] using u
  let H (a : ℝ) (x : Space) := f x * (F a x - F a 0)
  have z : Tendsto (fun a => ∫ x, H a x) (𝓝[>] 0) (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := H) (fun x => ‖f x‖ * (B+B))
      (Eventually.of_forall fun a => hi.aestronglyMeasurable.mul
        ((c a).sub continuous_const).aestronglyMeasurable) ?_ (hi.norm.mul_const _) ?_
    · filter_upwards with a
      filter_upwards with x
      unfold H
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (b a x) (b a 0)))
        (norm_nonneg _)
    filter_upwards with x
    simpa only [H,F,G,zero_add,mul_zero] using (gaussian_translated_difference hg hb x).const_mul
      (f x)
  rw [integral_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (e a ha).symm

end Zitter.SelfField
