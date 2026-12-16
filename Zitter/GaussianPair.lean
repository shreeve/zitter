/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialGaussian

/-!
# A positive quadratic form on integrable signed currents

A Gaussian at one width is the autocorrelation of a narrower one.
Two applications of Fubini therefore write the pairing as the
integral of a square. No squared-integrability of the input is assumed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}

theorem spatialGaussian_norm (ha : 0 ≤ a) (z : Space) : ‖spatialGaussian a z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (spatialGaussian_pos _ _).le]
  exact spatialGaussian_le_one ha z

private theorem gaussian_convolution_continuous (ha : 0 ≤ a) (hf : Integrable f) :
    Continuous (fun z => ∫ y, f y * spatialGaussian a (z-y)) ∧
    ∀ z, ‖∫ y, f y * spatialGaussian a (z-y)‖ ≤ ∫ y, ‖f y‖ := by
  have h := (spatialGaussian_smooth a).continuous
  have u (z : Space) : Continuous (fun y => spatialGaussian a (z-y)) :=
    h.comp (continuous_const.sub continuous_id)
  have k (z) : ∀ᵐ y, ‖f y * spatialGaussian a (z-y)‖ ≤ ‖f y‖ := by
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (spatialGaussian_norm ha _)
  refine ⟨continuous_of_dominated (fun z => hf.aestronglyMeasurable.mul
    (u z).aestronglyMeasurable) k hf.norm ?_,fun z => norm_integral_le_of_norm_le hf.norm (k z)⟩
  filter_upwards with y
  exact continuous_const.mul (h.comp (continuous_id.sub continuous_const))

private theorem gaussian_nested (ha : 0 < a) (hf : Integrable f) (x : Space) :
    (∫ z, spatialGaussian (2*a) (z-x) * (∫ y, f y * spatialGaussian (2*a) (z-y))) =
      (∫ z, spatialGaussian (4*a) z) * (∫ y, spatialGaussian a (y-x) * f y) := by
  let G := spatialGaussian (2*a)
  have ia : Integrable G := spatialGaussian_integrable (by positivity)
  have ca : Continuous G := (spatialGaussian_smooth _).continuous
  have b (z) : ‖G z‖ ≤ 1 := spatialGaussian_norm (by positivity) z
  have h : Integrable (fun p : Space × Space => (G (p.1-x) * f p.2) * G (p.1-p.2))
      (volume.prod volume) :=
    ((ia.comp_sub_right x).mul_prod hf).mul_bdd ((ca.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable) (Eventually.of_forall fun _ => b _)
  have e := integral_integral_swap
    (f := fun z y => (G (z-x) * f y) * G (z-y)) h
  have t (y) : (∫ z, G (z-x) * f y * G (z-y)) =
      (∫ z, spatialGaussian (4*a) z) * (spatialGaussian a (y-x) * f y) := by
    simp_rw [mul_right_comm (G (_-x)) (f y),integral_mul_const]
    unfold G
    rw [gaussian_overlap]
    ring
  simp only [t,integral_const_mul] at e
  simp only [mul_assoc,integral_const_mul] at e
  exact e

/-- Positivity of the Gaussian pairing, including sign-changing
components of an integrable spatial current. -/
theorem gaussian_pair_nonneg (ha : 0 < a) (hf : Integrable f) :
    0 ≤ ∫ x, f x * (∫ y, spatialGaussian a (y-x) * f y) := by
  let G := spatialGaussian (2*a)
  let H (z : Space) := ∫ y, f y * G (z-y)
  have ia : Integrable G := spatialGaussian_integrable (by positivity)
  have h : Continuous H ∧ ∀ z, ‖H z‖ ≤ ∫ y, ‖f y‖ :=
    gaussian_convolution_continuous (by positivity) hf
  have i : Integrable (fun p : Space × Space => (f p.1 * G (p.2-p.1)) * H p.2)
      (volume.prod volume) :=
    ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (hf.mul_prod ia)).mul_bdd (h.1.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun p => h.2 p.2)
  have e := integral_integral_swap (f := fun x z => f x * G (z-x) * H z) i
  have a₁ (x) : (∫ z, f x * G (z-x) * H z) =
      (∫ z, spatialGaussian (4*a) z) * (f x * ∫ y, spatialGaussian a (y-x) * f y) := by
    simp only [mul_assoc,integral_const_mul]
    unfold H G
    rw [gaussian_nested ha hf]
    ring
  have a₂ (z) : (∫ x, f x * G (z-x) * H z) = H z ^ 2 := by
    rw [integral_mul_const,sq]
  simp only [a₁,a₂,integral_const_mul] at e
  apply nonneg_of_mul_nonneg_right _ (spatialGaussian_integral_pos (show 0 < 4*a by positivity))
  rw [e]
  exact integral_nonneg fun _ => sq_nonneg _

end Zitter.SelfField
