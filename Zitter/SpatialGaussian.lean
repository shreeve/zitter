/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian
import Zitter.BallCapacity

/-!
# Gaussian tests on a spatial slice

The coefficient of |x|² is a positive inverse squared length.
The normalization of the integral will cancel. We use the Euclidean
radius in the exponential, independently of the norm on Space.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}

/-- Unnormalized spatial Gaussian with coefficient a. -/
def spatialGaussian (a : ℝ) (x : Space) : ℝ := exp (-a * radius3 x ^ 2)

theorem spatialGaussian_pos (a : ℝ) (x : Space) : 0 < spatialGaussian a x := exp_pos _

theorem spatialGaussian_le_one (ha : 0 ≤ a) (x : Space) : spatialGaussian a x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))

theorem spatialGaussian_smooth (a : ℝ) : ContDiff ℝ 2 (spatialGaussian a) := by
  unfold spatialGaussian
  simp_rw [radius3_sq]
  fun_prop

theorem spatialGaussian_integrable (ha : 0 < a) : Integrable (spatialGaussian a) := by
  have e : spatialGaussian a = fun x => ∏ i, exp (-a * (x i) ^ 2) := by
    funext x
    rw [spatialGaussian,radius3_sq,Finset.mul_sum,Real.exp_sum]
  rw [e]
  exact Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun _ t => exp (-a * t ^ 2)) (fun _ => integrable_exp_neg_mul_sq ha)

theorem spatialGaussian_zero_not_integrable : ¬ Integrable (spatialGaussian 0) := by
  have e : spatialGaussian 0 = fun _ => 1 := by ext; simp [spatialGaussian]
  rw [e,integrable_const_iff]
  rintro (h|h)
  · exact one_ne_zero h
  have z := measure_lt_top (volume : Measure Space) univ
  simp [Space, volume_pi] at z

theorem spatialGaussian_integral_pos (ha : 0 < a) : 0 < ∫ z, spatialGaussian a z :=
  integral_pos_of_integrable_nonneg_ne_zero (spatialGaussian_smooth a).continuous
    (spatialGaussian_integrable ha) (fun _ => (spatialGaussian_pos _ _).le)
      (spatialGaussian_pos _ 0).ne'

theorem spatialGaussian_scale (a s : ℝ) (x : Space) :
    spatialGaussian a (s • x) = spatialGaussian (a * s ^ 2) x := by
  simp only [spatialGaussian,radius3_sq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  congr 1
  ring

theorem spatialGaussian_pd (a : ℝ) (i : Fin 3) (x : Space) :
    pd (spatialGaussian a) i x = (-2 * a * x i) * spatialGaussian a x := by
  have h : Differentiable ℝ (fun y => radius3 y ^ 2) := by
    simp_rw [radius3_sq]
    fun_prop
  have e := ((h x).hasFDerivAt.const_mul (-a)).exp
  have z := radius3_sq_pd x i
  unfold pd at z ⊢
  erw [e.fderiv]
  simp only [smul_apply,smul_eq_mul,z,spatialGaussian]
  ring

theorem spatialGaussian_second (a : ℝ) (i : Fin 3) (x : Space) :
    pd (pd (spatialGaussian a) i) i x =
      (4 * a ^ 2 * x i ^ 2 - 2 * a) * spatialGaussian a x := by
  have p (i : Fin 3) : pd (fun z => -2 * a * z i) i x = -2 * a := by
    rw [pd_scalar (differentiable_apply _)]
    unfold pd
    erw [(hasFDerivAt_apply i x (𝕜 := ℝ)).fderiv]
    simp
  have q (i : Fin 3) : pd (spatialGaussian a) i =
      fun y => (-2 * a * y i) * spatialGaussian a y := funext (spatialGaussian_pd a i)
  have d (i : Fin 3) : Differentiable ℝ (fun y : Space => -2 * a * y i) := by fun_prop
  rw [q,pd_product (d i) ((spatialGaussian_smooth a).differentiable (by decide)),
    p,spatialGaussian_pd]
  ring

theorem spatialGaussian_laplacian (a : ℝ) (x : Space) :
    spatialLaplacian (spatialGaussian a) x =
      (4 * a ^ 2 * radius3 x ^ 2 - 6 * a) * spatialGaussian a x := by
  simp only [spatialLaplacian,spatialGaussian_second,radius3_sq,Fin.sum_univ_three]
  ring

/-- A polynomial prefactor can be absorbed by halving the
exponential coefficient. -/
theorem gaussian_moment_integrable (ha : 0 < a) :
    Integrable (fun z => (1 + radius3 z ^ 2) * spatialGaussian a z) := by
  have h : Continuous (fun z => (1 + radius3 z ^ 2) * spatialGaussian a z) := by
    have r : Continuous (fun z => radius3 z ^ 2) := by simp_rw [radius3_sq]; fun_prop
    exact (continuous_const.add r).mul (spatialGaussian_smooth a).continuous
  refine ((spatialGaussian_integrable (half_pos ha)).const_mul (1 + 2 / a)).mono'
    h.aestronglyMeasurable ?_
  filter_upwards with z
  have hp : 0 ≤ radius3 z ^ 2 := sq_nonneg _
  have e := Real.add_one_le_exp (a/2 * radius3 z ^ 2)
  have u : 1 + radius3 z ^ 2 ≤ (1 + 2/a) * exp (a/2 * radius3 z ^ 2) := by
    field_simp
    rw [show radius3 z ^ 2 * a / 2 = a/2 * radius3 z ^ 2 by ring]
    nlinarith [mul_nonneg (sq_nonneg a) hp, mul_le_mul_of_nonneg_left e ha.le]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (spatialGaussian_pos _ _).le)]
  refine (mul_le_mul_of_nonneg_right u (spatialGaussian_pos a z).le).trans_eq ?_
  rw [mul_assoc,spatialGaussian,← Real.exp_add,spatialGaussian]
  congr 2
  ring

/-- The autocorrelation of a Gaussian is a positive multiple
of a wider Gaussian. -/
theorem gaussian_overlap (a : ℝ) (x y : Space) :
    (∫ z, spatialGaussian (2*a) (z-x) * spatialGaussian (2*a) (z-y)) =
      spatialGaussian a (y-x) * ∫ z, spatialGaussian (4*a) z := by
  let u := (1/2:ℝ) • (x+y)
  have e (z : Space) :
      spatialGaussian (2*a) (z-x) * spatialGaussian (2*a) (z-y) =
        spatialGaussian a (y-x) * spatialGaussian (4*a) (z-u) := by
    simp only [spatialGaussian,← Real.exp_add,radius3_sq,Fin.sum_univ_three,
      Pi.sub_apply,u,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    congr 1
    ring
  simp only [e,integral_const_mul,integral_sub_right_eq_self]


theorem gaussian_derivatives_integrable (ha : 0 < a) (i : Fin 3) :
    Integrable (pd (spatialGaussian a) i) ∧ Integrable (pd (pd (spatialGaussian a) i) i) := by
  let G := spatialGaussian a
  have hi : Integrable G := spatialGaussian_integrable ha
  have ci : Continuous G := (spatialGaussian_smooth _).continuous
  have h (z : Space) : z i ^ 2 ≤ radius3 z ^ 2 := by
    rw [radius3_sq]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have u : Integrable (fun z => z i * G z) := by
    apply (gaussian_moment_integrable ha).mono'
      ((continuous_apply i).mul ci).aestronglyMeasurable
    filter_upwards with z
    change ‖z i * spatialGaussian a z‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (spatialGaussian_pos a z).le]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h z,sq_abs (z i)]) (spatialGaussian_pos _ _).le
  have v : Integrable (fun z => z i ^ 2 * G z) := by
    apply (gaussian_moment_integrable ha).mono'
      (((continuous_apply i).pow 2).mul ci).aestronglyMeasurable
    filter_upwards with z
    change ‖z i ^ 2 * spatialGaussian a z‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (spatialGaussian_pos a z).le]
    exact mul_le_mul_of_nonneg_right (by linarith [h z]) (spatialGaussian_pos _ _).le
  constructor
  · have t : pd G i = fun z => (-2 * a) * (z i * G z) := by
      funext z
      rw [← mul_assoc]
      exact spatialGaussian_pd a i z
    change Integrable (pd G i)
    rw [t]
    exact u.const_mul _
  have t : pd (pd G i) i = fun z => (4*a^2) * (z i ^ 2 * G z) - 2*a * G z := by
    funext z
    rw [← mul_assoc,← sub_mul]
    exact spatialGaussian_second a i z
  change Integrable (pd (pd G i) i)
  rw [t]
  exact (v.const_mul _).sub (hi.const_mul _)

end Zitter.SelfField
