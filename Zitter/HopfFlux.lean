/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeightedFlux
import Zitter.SpatialLaplacian
import Zitter.HopfBend

/-!
# A spatial flux for the distribution of the Hopf coordinates

Write w = (1 + |x|²)⁻¹ and u = |ξ|² = 4w²(x₁² + x₂²).
The auxiliary vector V = ((2w-1)x₁, (2w-1)x₂, -x₃) has
div(w² V) = w²(1-3u) and V · ∇u = 2u(1-u).
This vector is a test for the volume integral, not a physical velocity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real


private abbrev w := radialWeight 1
private def ramp (i : Fin 3) := if i = 2 then (0 : ℝ) else 2
private def drift (i : Fin 3) (x : Space) := x i * (ramp i * w x - 1)
private def u (x : Space) := ‖hopfU (slice 0 x)‖^2

private theorem u_eq (x : Space) :
    u x = 4 * (x 0 ^ 2 + x 1 ^ 2) * w x ^ 2 := by
  rw [w,u,hopfU_length,← lossDen_slice 0,inv_pow,← div_eq_mul_inv]
  rfl

private theorem u_range (x : Space) : u x ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,(le_add_of_nonneg_right (sq_nonneg _)).trans (hopf_coordinates (slice 0 x)).le⟩

private theorem w_smooth : ContDiff ℝ 1 w := radialWeight_smooth _
private theorem u_smooth : ContDiff ℝ 1 u := by
  simp_rw [show u = fun x => 4 * (x 0 ^ 2 + x 1 ^ 2) * w x ^ 2 from funext u_eq]
  exact ContDiff.mul (by fun_prop) (w_smooth.pow _)

private theorem drift_smooth (i : Fin 3) : ContDiff ℝ 1 (drift i) :=
  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul ((contDiff_const.mul w_smooth).sub contDiff_const)

private theorem drift_bound (i : Fin 3) (x : Space) : ‖drift i x‖ ≤ ‖x i‖ := by
  rw [drift,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨a,b⟩ := radialWeight_range 1 x
  unfold ramp w
  split <;> constructor <;> linarith

private theorem pd_w (x : Space) (i : Fin 3) :
    pd w i x = -2 * x i * w x ^ 2 := by
  rw [radialWeight_pd]
  unfold w radialWeight
  rw [inv_pow]
  ring

private theorem pd_drift (x : Space) (i : Fin 3) :
    pd (drift i) i x = ramp i * w x - 1 - 2 * ramp i * x i ^ 2 * w x ^ 2 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).mul
    ((((w_smooth.differentiable one_ne_zero x).hasFDerivAt).const_mul (ramp i)).sub_const 1)
  have j := pd_w x i
  unfold pd at j ⊢
  unfold drift
  erw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same, j]
  ring

private theorem w_normal (x : Space) : (1 + (x 0^2+x 1^2+x 2^2)) * w x = 1 := by
  simp only [w,radialWeight,one_pow,one_mul,radius3_sq,Fin.sum_univ_three]
  exact mul_inv_cancel₀ (by positivity)

private theorem drift_w (x : Space) :
    ∑ i, drift i x * pd w i x = w x * (2 - 2*w x - u x) := by
  simp only [pd_w,Fin.sum_univ_three,drift,u_eq]
  norm_num [ramp]
  linear_combination 2 * w x * w_normal x

private theorem drift_div (x : Space) :
    ∑ i, pd (drift i) i x = 4 * w x - 3 - u x := by
  simp only [pd_drift,Fin.sum_univ_three,u_eq]
  norm_num [ramp]
  ring

private theorem drift_product {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : Space) :
    ∑ i, drift i x * pd (fun y => f y * g y) i x =
      f x * ∑ i, drift i x * pd g i x + g x * ∑ i, drift i x * pd f i x := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pd_product (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)]
  ring

private theorem drift_density (x : Space) :
    ∑ i, drift i x * pd (fun y => w y ^ 2) i x =
      2 * w x ^ 2 * (2 - 2*w x - u x) := by
  simp only [sq,drift_product w_smooth w_smooth,drift_w]
  ring

private theorem drift_u (x : Space) :
    ∑ i, drift i x * pd u i x = 2 * u x * (1 - u x) := by
  let A := fun y : Space => 4 * (y 0^2+y 1^2)
  have d : ContDiff ℝ 1 A := by unfold A; fun_prop
  have e (i : Fin 3) : pd A i x =
      8 * (x 0 * (Pi.single i 1 : Space) 0 + x 1 * (Pi.single i 1 : Space) 1) := by
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) 0 x).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) 1 x).pow 2)).const_mul 4
    unfold pd A
    erw [h.fderiv]
    norm_num
    ring
  have a : ∑ i, drift i x * pd A i x = 2 * A x * (2*w x-1) := by
    simp only [e,Fin.sum_univ_three,drift,A]
    norm_num [ramp,Pi.single_apply]
    ring
  have q : u = fun y => A y * w y ^ 2 := funext u_eq
  rw [q,drift_product d (w_smooth.pow 2),a,drift_density,q]
  ring

private theorem drift_composition {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : Space) :
    ∑ i, drift i x * pd (f ∘ u) i x =
      deriv f (u x) * (2 * u x * (1 - u x)) := by
  rw [← drift_u,Finset.mul_sum]
  have h := ((hf.differentiable one_ne_zero (u x)).hasDerivAt).comp_hasFDerivAt x
    (u_smooth.differentiable one_ne_zero x).hasFDerivAt
  apply Finset.sum_congr rfl
  intro i _
  unfold pd
  rw [h.fderiv,smul_apply,smul_eq_mul]
  ring

private theorem drift_test {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : Space) :
    ∑ i, pd (fun y => drift i y * (w y ^ 2 * f (u y))) i x =
      w x ^ 2 * ((1 - 3*u x) * f (u x) + 2 * u x * (1-u x) * deriv f (u x)) := by
  let H := fun y => w y ^ 2 * (f ∘ u) y
  have dh : ContDiff ℝ 1 H := (w_smooth.pow 2).mul (hf.comp u_smooth)
  have h : ∑ i, pd (fun y => drift i y * H y) i x =
      (∑ i, drift i x * pd H i x) + H x * ∑ i, pd (drift i) i x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => pd_product
      ((drift_smooth i).differentiable one_ne_zero) (dh.differentiable one_ne_zero) i x
  change ∑ i, pd (fun y => drift i y * H y) i x = _
  rw [h,drift_div]
  unfold H
  rw [drift_product (w_smooth.pow 2) (hf.comp u_smooth),drift_density,drift_composition hf,
    Function.comp_apply]
  ring

/-- The spatial measure of any continuous function of |ξ|², with
the squared Loss--Yau seed as weight, is finite. -/
theorem hopf_test_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => radialWeight 1 x ^ 2 * f (‖hopfU (slice 0 x)‖ ^ 2)) := by
  have h : Integrable (fun x => w x ^ 2) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.1.trans_ne (by positivity))
  obtain ⟨C,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have c : Continuous (fun x => w x ^ 2 * f (u x)) :=
    (w_smooth.continuous.pow 2).mul (hf.comp u_smooth.continuous)
  apply (h.mul_const C).mono' c.aestronglyMeasurable
  filter_upwards with x
  change ‖w x ^ 2 * f (u x)‖ ≤ w x ^ 2 * C
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b _ (u_range x)) (sq_nonneg _)

/-- A first-order integral identity for the distribution of |ξ|².
All of space is included, in particular the axis and the equator. -/
theorem hopf_weight_balance {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let B := fun y => (1 - 3*y) * f y + 2*y*(1-y) * deriv f y
    (∫ x, radialWeight 1 x ^ 2 * B (‖hopfU (slice 0 x)‖ ^ 2)) = 0 := by
  intro B
  let F := fun i x => drift i x * (w x ^ 2 * f (u x))
  have hF : ∀ i, ContDiff ℝ 1 (F i) :=
    fun i => (drift_smooth i).mul ((w_smooth.pow 2).mul (hf.comp u_smooth))
  have hB : Continuous B := by
    have c := hf.continuous
    have c' := hf.continuous_deriv le_rfl
    unfold B
    fun_prop
  apply weighted_divergence_zero hF (hopf_test_integrable hf.continuous).norm
    (fun x => norm_nonneg _) _ (hopf_test_integrable hB) (drift_test hf)
  intro i x
  unfold F
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (drift_bound i x) (norm_nonneg _)

end Zitter.SelfField
