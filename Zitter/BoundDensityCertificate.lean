/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticError

/-!
# A computable lower certificate and a matching upper certificate
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B L r : ℝ} {V n X : ℝ → ℝ} {a : Orbital}

/-- A bounded differentiable trial ratio. No endpoint condition or equation
of motion, and no prescribed relation to the trial density. -/
structure TrialAngle (X : ℝ → ℝ) : Prop where
  range : ∀ r, 0 < r → X r ∈ Icc (0 : ℝ) 1
  diff : ∀ r, 0 < r → DifferentiableAt ℝ X r

/-- Local trial energy. The certificate is a pointwise lower bound on this
explicit expression on the entire open ray. -/
def localLevel (m : ℝ) (V X : ℝ → ℝ) (r : ℝ) :=
  V r + (deriv X r + m * (1 - X r ^ 2) + 2 * X r / r) / (1 + X r ^ 2)

theorem const_trial_iff (a : ℝ) : TrialAngle (fun _ => a) ↔ a ∈ Icc (0 : ℝ) 1 :=
  ⟨fun h => h.range _ one_pos,
    fun h => ⟨fun _ _ => h, fun _ _ => differentiableAt_const _⟩⟩

theorem Fits.optimal_angle (f : Fits m z V a) :
    TrialAngle (fun r => a.Q r / a.P r) ∧
      ∀ r, 0 < r → localLevel m V (fun r => a.Q r / a.P r) r = a.E := by
  have d := fun r hr => f.radial.ratio_deriv hr (f.pos r hr)
  refine ⟨⟨fun _ hr => Ioo_subset_Icc_self (f.angle_interior hr),
    fun _ hr => (d _ hr).differentiableAt⟩, ?_⟩
  intro r hr
  rw [localLevel, (d _ hr).deriv]
  have := f.pos r hr
  field_simp
  ring

theorem TrialAngle.end_limit (h : TrialAngle X) {l : Filter ℝ} (v : ∀ᶠ r in l, 0 < r)
    (p : Tendsto n l (𝓝 0)) : Tendsto (fun r => arctan (X r) * n r) l (𝓝 0) := by
  have y := p.abs.const_mul (π / 4)
  rw [abs_zero, mul_zero] at y
  refine squeeze_zero_norm' ?_ y
  filter_upwards [v] with r hr
  have i := h.range r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (arctan_nonneg.mpr i.1)]
  exact mul_le_mul_of_nonneg_right ((arctan_mono i.2).trans_eq arctan_one) (abs_nonneg _)

/-- A residual tested against a trial angle bounds every scalar trial energy. -/
theorem Fits.angle_lower (f : Fits m z V a) (h : TrialAngle X)
    (b : ∀ r, 0 < r → L ≤ localLevel m V X r) (u : TrialDensity n) :
    L ≤ densityEnergy m V n := by
  have c : IntegrableOn (fun r => densityKinetic m n r + V r * n r) (Ioi 0) :=
    (u.kinetic_int f.mass).add (u.potential_int f)
  have i := u.norm.integrable.const_mul L
  have j : IntegrableOn (fun r => L * n r - (densityKinetic m n r + V r * n r)) (Ioi 0) :=
    i.sub c
  have t := ray_below (h.end_limit (l := 𝓝[>] 0) self_mem_nhdsWithin u.limits.1)
    (h.end_limit (eventually_gt_atTop 0) u.limits.2) j (by
      intro r hr
      have d := (hasDerivAt_arctan _).comp r (h.diff _ hr).hasDerivAt
      refine ⟨_, d.mul (u.diff _ hr).hasDerivAt, ?_⟩
      have p := mul_le_mul_of_nonneg_right (b r hr) (u.nonneg r hr)
      have a' := localPlane_le (m * n r) (n r / r) (deriv n r) (h.range r hr)
      simp only [localLevel, localPlane, densityKinetic, Function.comp_apply] at p a' ⊢
      simp only [div_eq_mul_inv] at p a' ⊢
      linarith only [p, a'])
  rw [integral_sub i c, integral_const_mul] at t
  exact (le_div_iff₀ u.live).mpr (sub_nonpos.mp t)

/-- Equality of the lower and upper optimizations. The lower uses one
differentiable ratio, the upper one nonnegative probability density. -/
theorem density_dual (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    IsGreatest {L : ℝ | ∃ X, TrialAngle X ∧ ∀ r, 0 < r → L ≤ localLevel m (shells μ) X r}
      (sInf (finiteLevels m (shells μ))) := by
  have f := orbital_spec μ hm hz hu
  rw [f.finite_least.csInf_eq]
  refine ⟨⟨_, f.optimal_angle.1, fun _ hr => (f.optimal_angle.2 _ hr).ge⟩, ?_⟩
  rintro _ ⟨X, h, b⟩
  exact (f.angle_lower h b f.trial).trans_eq f.density_exact

/-- No unknown eigenvalue occurs in the error budget. -/
theorem density_certificate (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (u : TrialDensity n) (h : TrialAngle X)
    (b : ∀ r, 0 < r → L ≤ localLevel m (shells μ) X r) :
    let U := densityEnergy m (shells μ) n
    (orbital μ m).E ∈ Icc L U ∧
    9 * m * root (μ.real univ) * (magneticG μ B m - trialG m (μ.real univ) n) ^ 2 ≤
      32 * (μ.real univ) ^ 2 * (U - L) := by
  have f := orbital_spec μ hm hz hu
  have i := (f.angle_lower h b f.trial).trans_eq f.density_exact
  have j := (density_magnetic_error μ hm hz hu hB u).trans (sub_le_sub_left i _)
  unfold curvature at j
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at j
  exact ⟨⟨i, (f.density_bound u).1⟩, by linarith only [j]⟩

end Zitter.BoundElectron
