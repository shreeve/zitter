/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# Integrable subharmonic functions on a spatial slice

Work directly with the three coordinate partial derivatives,
independently of the choice of norm on the finite product space.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
variable {f g : Space → ℝ} {u : Space}

/-- The sum of the three pure second coordinate derivatives. -/
def spatialLaplacian (f : Space → ℝ) (u : Space) : ℝ := ∑ i, pd (pd f i) i u

theorem pd_smooth (hf : ContDiff ℝ 2 f) (i : Fin 3) : ContDiff ℝ 1 (pd f i) :=
  (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem laplacian_continuous (hf : ContDiff ℝ 2 f) : Continuous (spatialLaplacian f) :=
  continuous_finsetSum _ fun i _ => continuous_pd (pd_smooth hf i) i

theorem pd_product (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (u : Space) :
    pd (fun z => f z * g z) i u = f u * pd g i u + g u * pd f i u := by
  have e := (hf u).hasFDerivAt.mul (hg u).hasFDerivAt
  unfold pd
  erw [e.fderiv]
  simp

theorem pd_scalar (hf : Differentiable ℝ f) (r : ℝ) (i : Fin 3) (u : Space) :
    pd (fun z => r * f z) i u = r * pd f i u := by
  have h := (hf u).hasFDerivAt.const_smul r
  unfold pd
  erw [h.fderiv]
  rfl

theorem laplacian_examples (u : Space) :
    spatialLaplacian (fun _ => 1) u = 0 ∧ spatialLaplacian (fun z => z 0 * z 0) u = 2 := by
  have d : Differentiable ℝ (fun z : Space => z 0) := differentiable_apply _
  have e (z : Space) (i : Fin 3) : pd (fun x => x 0) i z = (Pi.single i 1 : Space) 0 := by
    unfold pd
    erw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.fderiv]
    rfl
  constructor
  · unfold spatialLaplacian pd
    simp
  have h (i : Fin 3) : pd (fun z => z 0 * z 0) i =
      fun z => (2 * (Pi.single i 1 : Space) 0) * z 0 := by
    funext z
    rw [pd_product d d, e]
    ring
  simp [spatialLaplacian, h, pd_scalar d, e, Fin.sum_univ_three]

theorem laplacian_congr (h : f =ᶠ[𝓝 u] g) : spatialLaplacian f u = spatialLaplacian g u := by
  have e (i : Fin 3) : pd f i =ᶠ[𝓝 u] pd g i := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [pd, hy.fderiv_eq, pd]
  apply Finset.sum_congr rfl
  intro i _
  rw [pd, (e i).fderiv_eq]
  rfl

private theorem support_laplacian (hc : HasCompactSupport g) :
    HasCompactSupport (spatialLaplacian g) := by
  have h (i : Fin 3) := hasCompactSupport_pd (hasCompactSupport_pd hc i) i
  unfold spatialLaplacian; simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- Twice integrating by parts requires no integrability of the
first or second derivatives of f at spatial infinity. -/
theorem test_laplacian (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    (∫ x, g x * spatialLaplacian f x) = ∫ x, spatialLaplacian g x * f x := by
  have k := test_divergence (F := pd f) (g := spatialLaplacian f) (pd_smooth hf)
    (hg.of_le (by decide)) hc (fun _ => rfl)
  have hi (i) : Integrable (fun z => pd (pd g i) i z * f z) :=
    ((continuous_pd (pd_smooth hg i) i).mul hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hasCompactSupport_pd hc i) i).mul_right
  have e (i) : (∫ x, pd g i x * pd f i x) = -∫ x, pd (pd g i) i x * f x := by
    have h := pd_smooth hg i
    have w := hasCompactSupport_pd hc i
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := pd g i) (g := f)
      (v := Pi.single i 1) (hi i)
      ((h.continuous.mul (pd_smooth hf i).continuous).integrable_of_hasCompactSupport w.mul_right)
      ((h.continuous.mul hf.continuous).integrable_of_hasCompactSupport w.mul_right)
      (fun x _ => h.differentiable one_ne_zero x)
      (fun x _ => hf.differentiable (by decide) x)
  rw [k]
  simp only [e, Finset.sum_neg_distrib, neg_neg, spatialLaplacian, Finset.sum_mul]
  exact (integral_finsetSum _ (fun i _ => hi i)).symm

theorem scaled_laplacian (hg : ContDiff ℝ 2 g) (r : ℝ) (y : Space) :
    spatialLaplacian (fun z => g (r • z)) y = r^2 * spatialLaplacian g (r • y) := by
  have e {h : Space → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin 3) :
      pd (fun z => h (r • z)) i = fun z => r * pd h i (r • z) := by
    funext z
    simpa only [sub_zero] using scaled_pd hh r 0 z i
  rw [spatialLaplacian, spatialLaplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Differentiable ℝ (fun z => pd g i (r • z)) :=
    ((pd_smooth hg i).differentiable one_ne_zero).comp
      (by fun_prop : Differentiable ℝ (fun z : Space => r • z))
  rw [e (hg.of_le (by decide)), pd_scalar h, e (pd_smooth hg i)]
  ring

private theorem laplacian_limit (hf : ContDiff ℝ 2 f) (hi : Integrable g)
    (hb : ∀ x, ‖f x‖ ≤ (1 + ‖x‖ ^ 2) * g x) (χ : ContDiffBump (0 : Space)) :
    Tendsto (fun r : ℝ => ∫ x, χ (r • x) * spatialLaplacian f x) (𝓝[>] 0) (𝓝 0) := by
  have c := laplacian_continuous (f := χ) χ.contDiff
  have u : Continuous (fun x : Space => 1 + ‖x‖ ^ 2) := by fun_prop
  obtain ⟨C,hC⟩ := ((support_laplacian χ.hasCompactSupport).mul_right
    (f' := fun x => 1 + ‖x‖ ^ 2)).exists_bound_of_continuous (c.mul u)
  let U (r : ℝ) (x : Space) := r^2 * spatialLaplacian χ (r • x) * f x
  have h : Tendsto (fun r => ∫ x, U r x) (𝓝 (0 : ℝ)) (𝓝 0) := by
    nth_rw 2 [← integral_zero Space ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (F := U) (fun x => C * ‖g x‖)
    · filter_upwards with r
      have t : Continuous (fun x : Space => r • x) := by fun_prop
      exact ((continuous_const.mul (c.comp t)).mul hf.continuous).aestronglyMeasurable
    · have small : ∀ᶠ r in 𝓝 (0 : ℝ), r^2 < 1 :=
        (continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [small] with r hr
      have h1 : r^2 ≤ 1 := hr.le
      filter_upwards with x
      have b : r^2 * (1 + ‖x‖ ^ 2) ≤ 1 + ‖r • x‖^2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        linarith
      have e := hC (r • x)
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (1 + _),
        abs_of_nonneg (by positivity : 0 ≤ 1 + ‖r • x‖^2)] at e
      have a : r^2 * ‖spatialLaplacian χ (r • x)‖ * (1 + ‖x‖ ^ 2) ≤ C := by
        rw [mul_comm (r^2), mul_assoc]
        exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans e
      unfold U
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
      have w := (hb x).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))
      exact (mul_le_mul_of_nonneg_left w (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a (norm_nonneg _))
    · exact hi.norm.const_mul _
    · filter_upwards with x
      have k : Continuous (fun r : ℝ => U r x) :=
        ((continuous_id.pow 2).mul (c.comp (by fun_prop : Continuous (fun r : ℝ => r • x)))).mul
          continuous_const
      simpa [U] using k.tendsto 0
  apply (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : ContDiff ℝ 2 (fun x : Space => χ (r • x)) :=
    χ.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun x : Space => r • x))
  have cp := χ.hasCompactSupport.comp_smul (ne_of_gt (show 0 < r from hr))
  rw [test_laplacian hf hc cp]
  simp only [U, scaled_laplacian χ.contDiff]

/-- A C² subharmonic function is harmonic even if it grows by a
quadratic factor relative to an integrable envelope. -/
theorem weighted_laplacian_zero (hf : ContDiff ℝ 2 f) (hi : Integrable g)
    (hb : ∀ x, ‖f x‖ ≤ (1 + ‖x‖ ^ 2) * g x)
    (hn : ∀ x, 0 ≤ spatialLaplacian f x) (u : Space) :
    spatialLaplacian f u = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1,2,one_pos,one_lt_two⟩
  let b : ContDiffBump u := ⟨1,2,one_pos,one_lt_two⟩
  let G x := b x * spatialLaplacian f x
  have cg : Continuous G := b.continuous.mul (laplacian_continuous hf)
  have ig : Integrable G := cg.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  have ng : 0 ≤ G := fun x => mul_nonneg b.nonneg (hn x)
  have z : (∫ x, G x) ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((bump_limit χ ig).mono_left nhdsWithin_le_nhds)
      (laplacian_limit hf hi hb χ)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := χ.hasCompactSupport.comp_smul (ne_of_gt (show 0 < r from hr))
    have cp : Continuous (fun x : Space => χ (r • x)) :=
      χ.continuous.comp (by fun_prop : Continuous (fun x : Space => r • x))
    apply integral_mono ((cp.mul cg).integrable_of_hasCompactSupport hp.mul_right)
      ((cp.mul (laplacian_continuous hf)).integrable_of_hasCompactSupport hp.mul_right)
    exact fun x => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hn x) b.le_one) χ.nonneg
  have ze := (integral_eq_zero_iff_of_nonneg ng ig).mp (z.antisymm (integral_nonneg ng))
  have e := congrFun (Measure.eq_of_ae_eq ze cg continuous_zero) u
  have one : b u = 1 := b.eventuallyEq_one.eq_of_nhds
  simpa only [G, one, one_mul, Pi.zero_apply] using e

/-- An integrable C² function with nonnegative Laplacian is
harmonic. Only f itself is assumed integrable. -/
theorem laplacian_zero (hf : ContDiff ℝ 2 f) (hi : Integrable f)
    (hn : ∀ x, 0 ≤ spatialLaplacian f x) (u : Space) :
    spatialLaplacian f u = 0 := by
  apply weighted_laplacian_zero hf hi.norm _ hn u
  intro x
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem zero_of_integrable_flat (hf : Differentiable ℝ f) (hi : Integrable f)
    (h : ∀ u i, pd f i u = 0) (u : Space) : f u = 0 := by
  have d (y : Space) : fderiv ℝ f y = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i, v i • (Pi.single i 1 : Space) := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    rw [hv, map_sum]
    unfold pd at h
    simp only [map_smul, h, smul_zero, Finset.sum_const_zero, zero_apply]
  have e : f = fun _ => f u := funext fun v => is_const_of_fderiv_eq_zero hf d v u
  rw [e, integrable_const_iff] at hi
  rcases hi with z|fin
  · exact z
  have t := measure_lt_top (volume : Measure Space) univ
  simp [Space, volume_pi] at t

end Zitter.SelfField
