/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CapacityProfile
import Zitter.GaussCharge

/-!
# Euclidean balls and the constant in the Gauss test

The fields use the coordinate product norm. Use the volume-preserving
map to Euclidean three-space for radial integration, and compute all
three partial derivatives in the original coordinates.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

private abbrev V3 := EuclideanSpace ℝ (Fin 3)
private abbrev iso : Space ≃L[ℝ] V3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

/-- Euclidean radius, distinct from the maximum norm on Space. -/
def radius3 (x : Space) := ‖iso x‖

theorem radius3_sq (x : Space) : radius3 x ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem radius3_zero_iff (x : Space) : radius3 x = 0 ↔ x = 0 := by simp [radius3]

theorem radius3_compare (x : Space) : ‖x‖ ≤ radius3 x ∧ radius3 x ≤ √3 * ‖x‖ := by
  have h : 0 ≤ radius3 x := norm_nonneg _
  refine ⟨(pi_norm_le_iff_of_nonneg h).mpr (fun i => PiLp.norm_apply_le (iso x) i), ?_⟩
  rw [← sq_le_sq₀ h (by positivity), radius3_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have a (i) : x i ^ 2 ≤ ‖x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
  rw [Fin.sum_univ_three]
  linarith [a 0, a 1, a 2]

variable {F g : ℝ → ℝ} {R B d : ℝ}

theorem radius3_sq_pd (x : Space) (i : Fin 3) :
    pd (fun y => radius3 y ^ 2) i x = 2 * x i := by
  have d := (iso.hasFDerivAt (x := x)).norm_sq
  have w : ⟪iso x, iso (Pi.single i 1)⟫ = x i := by
    rw [PiLp.inner_apply]
    change ∑ j, ⟪x j, (Pi.single i (1 : ℝ) : Space) j⟫ = x i
    simp [Pi.single_apply]
  unfold pd radius3
  rw [d.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, w]
  rw [two_smul, two_mul]

private theorem radius3_pd {x : Space} (h : x ≠ 0) (i : Fin 3) :
    pd radius3 i x = x i / radius3 x := by
  have nz : radius3 x ≠ 0 := mt (radius3_zero_iff x).mp h
  have d : DifferentiableAt ℝ radius3 x := iso.differentiableAt.norm ℝ (by simpa using h)
  have v := radius3_sq_pd x i
  unfold pd at v ⊢
  simp only [sq] at v
  erw [(d.hasFDerivAt.mul d.hasFDerivAt).fderiv] at v
  simp only [add_apply, smul_apply, smul_eq_mul] at v
  apply (eq_div_iff nz).mpr
  linarith

private theorem radial_constant (hr : 0 < R) (flat : ∀ r ≤ R, F r = F 0) :
    (fun x => F (radius3 x)) =ᶠ[𝓝 0] fun _ => F 0 := by
  have c : Continuous radius3 := iso.continuous.norm
  have h : radius3 0 < R := ((radius3_zero_iff _).mpr rfl).trans_lt hr
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with x hx
  exact flat _ hx.le

private theorem radial_smooth (hf : ContDiff ℝ 1 F) (hr : 0 < R)
    (flat : ∀ r ≤ R, F r = F 0) : ContDiff ℝ 1 (fun x => F (radius3 x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (radial_constant hr flat)
  · exact hf.contDiffAt.comp x (iso.contDiff.contDiffAt.norm ℝ (by simpa using h))

private theorem radial_gradient (hr : 0 < R) (flat : ∀ r ≤ R, F r = F 0)
    (hg : g 0 = 0) (der : ∀ r, HasDerivAt F (-g r) r) (x : Space) :
    ∑ i, pd (fun y => F (radius3 y)) i x ^ 2 = g (radius3 x) ^ 2 := by
  by_cases h : x = 0
  · subst x
    simp [pd, (radial_constant hr flat).fderiv_eq, (radius3_zero_iff 0).mpr rfl, hg]
  have nz : radius3 x ≠ 0 := mt (radius3_zero_iff x).mp h
  have hd : DifferentiableAt ℝ radius3 x := iso.differentiableAt.norm ℝ (by simpa using h)
  have w (i) : pd (fun y => F (radius3 y)) i x = -g (radius3 x) * (x i / radius3 x) := by
    rw [← radius3_pd h, pd, pd]
    exact congrArg (fun f : Space →L[ℝ] ℝ => f (Pi.single i 1))
      ((der (radius3 x)).comp_hasFDerivAt x hd.hasFDerivAt).fderiv
  simp_rw [w, mul_pow, div_pow]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← radius3_sq, div_self (pow_ne_zero _ nz),
    mul_one, neg_sq]

theorem radial_integral (u : ℝ → ℝ) :
    (∫ x, u (radius3 x)) = 4*π * ∫ r in Ioi (0 : ℝ), r^2 * u r := by
  have e : (∫ x, u (radius3 x)) = ∫ x : V3, u ‖x‖ :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 Space).measurableEmbedding (fun x : V3 => u ‖x‖)
  rw [e, integral_fun_norm_addHaar volume u, show Module.finrank ℝ V3 = 3 by simp [V3],
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

private theorem radial_energy (hr : 0 < R) (hf : ContDiff ℝ 1 F)
    (flat : ∀ r ≤ R, F r = F 0) (hg : g 0 = 0) (der : ∀ r, HasDerivAt F (-g r) r)
    (cp : HasCompactSupport (fun x => F (radius3 x))) :
    (∑ i, ∫ x, pd (fun y => F (radius3 y)) i x ^ 2) =
      4*π * ∫ r in Ioi (0 : ℝ), r^2 * g r ^ 2 := by
  rw [← integral_finsetSum _
    (fun i _ => grad_square (radial_smooth hf hr flat) cp i)]
  simp_rw [radial_gradient hr flat hg der]
  exact radial_integral fun r => g r ^ 2

/-- Given a Euclidean ball and *any* larger d, obtain a compact C¹
test equal to one on that ball with squared gradient integral at most
4πd. No radial symmetry of the fields is imposed. -/
theorem ball_tests (hr : 0 < R) (hd : R < d) (y : Space) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, radius3 (x - y) ≤ R → f x = 1) ∧
      (∑ i, ∫ x, pd f i x ^ 2) ≤ 4*π*d := by
  obtain ⟨F, g, B, _, smooth, hz, der, pos, flat, out, height, cost⟩ := capacity_profile hr hd
  have c := (inv_pos.mpr (hr.trans hd)).trans_le height
  let u (r) := (F 0)⁻¹ * F r
  let v (r) := (F 0)⁻¹ * g r
  have h : ContDiff ℝ 1 u := contDiff_const.mul smooth
  have k (r) (le : r ≤ R) : u r = u 0 := by unfold u; rw [flat r le]
  have z : v 0 = 0 := by simp [v, hz]
  have dv (r) : HasDerivAt u (-v r) r := by
    simpa only [mul_neg] using (der r).const_mul (F 0)⁻¹
  let f (x : Space) := u (radius3 x)
  have hf : ContDiff ℝ 1 f := radial_smooth h hr k
  have cp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact mul_eq_zero_of_right _ (out _ (hx.le.trans (radius3_compare x).1))
  refine ⟨fun x => f (x-y), hf.comp (contDiff_id.sub contDiff_const),
    cp.comp_homeomorph (Homeomorph.subRight y), fun x => mul_nonneg (inv_pos.mpr c).le
    (pos _), ?_, ?_⟩
  · intro x hx
    exact (k _ hx).trans (inv_mul_cancel₀ c.ne')
  · have p (x : Space) (i) : pd (fun w => f (w-y)) i x = pd f i (x-y) := by
      simpa using scaled_pd hf 1 y x i
    have m (i : Fin 3) : (∫ x, pd (fun w => f (w-y)) i x ^ 2) = ∫ x, pd f i x ^ 2 := by
      simp_rw [p]
      exact integral_sub_right_eq_self (fun w => pd f i w ^ 2) y
    simp_rw [m]
    rw [radial_energy hr h k z dv cp]
    have j (t : ℝ) : t^2 * v t ^ 2 = (F 0)⁻¹ ^ 2 * (t^2 * g t ^ 2) := by unfold v; ring
    simp_rw [j]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_of_nonneg_left cost (sq_nonneg ((F 0)⁻¹))).trans
    rw [sq, mul_assoc, inv_mul_cancel₀ c.ne', mul_one]
    exact (inv_le_comm₀ c (hr.trans hd)).mpr height

end Zitter.SelfField
