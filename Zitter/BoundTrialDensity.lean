/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlaneSlope

/-!
# Trial densities for a scalar variational principle
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- A nonnegative radial density n(r) dr, up to normalization. The class
is independent of the mass and the charge. No angle, orbital, eigenvalue,
potential or equation of motion enters. Zeros are permitted. -/
structure TrialDensity (n : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 < r → 0 ≤ n r
  live : 0 < ∫ r in Ioi (0 : ℝ), n r
  norm : IntegrableOn n (Ioi 0)
  coulomb : IntegrableOn (fun r => n r / r) (Ioi 0)
  diff : ∀ r, 0 < r → DifferentiableAt ℝ n r
  cont : ContinuousOn (deriv n) (Ioi 0)
  slope : IntegrableOn (deriv n) (Ioi 0)

variable {n V : ℝ → ℝ} {m r z : ℝ} {a : Orbital}

theorem no_empty_trial : ¬ TrialDensity (fun _ => 0) := by
  intro h
  simpa using h.live

theorem TrialDensity.limits (u : TrialDensity n) :
    Tendsto n (𝓝[>] 0) (𝓝 0) ∧ Tendsto n atTop (𝓝 0) :=
  finite_limits u.norm u.coulomb u.slope (fun hr => (u.diff _ hr).hasDerivAt)

theorem Fits.trial (f : Fits m z V a) : TrialDensity (density a.P a.Q) := by
  have c := f.radial.channel
  have u := f.localized.norm
  have v := f.coulomb_int
  refine ⟨fun _ hr => (density_positive (f.pos _ hr) _).le,
    f.radial.weight_pos f.regular f.localized, u, v,
    fun _ hr => (f.radial.density_deriv hr).differentiableAt, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun r =>
      2 * balance a.P a.Q r / r - 2 * m * flow a.P a.Q r) ?_
      (fun _ hr => (f.radial.density_deriv hr).deriv)
    exact fun _ hr => (((continuousAt_const.mul (f.radial.balance_cont hr)).div
      continuousAt_id (mem_Ioi.mp hr).ne').sub
        (continuousAt_const.mul (f.radial.flow_cont hr))).continuousWithinAt
  · apply (c.derivative_int u v).congr_fun _ measurableSet_Ioi
    exact fun _ hr => (c.density_step hr).deriv.symm

/-- Free energy integrand for the density n and its ordinary derivative. -/
def densityKinetic (m : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  localKinetic (m * n r) (n r / r) (deriv n r)

/-- Energy per unit probability including the rest term. -/
def densityEnergy (m : ℝ) (V n : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), densityKinetic m n r + V r * n r) / ∫ r in Ioi (0 : ℝ), n r

theorem TrialDensity.kinetic_cont (u : TrialDensity n) (m : ℝ) :
    ContinuousOn (densityKinetic m n) (Ioi 0) := by
  have c : ContinuousOn n (Ioi 0) := fun _ hr =>
    (u.diff _ hr).continuousAt.continuousWithinAt
  have h : ContinuousOn (fun r => (m * n r, n r / r, deriv n r)) (Ioi 0) :=
    (continuousOn_const.mul c).prodMk
      ((c.div continuousOn_id (fun _ hr => (mem_Ioi.mp hr).ne')).prodMk u.cont)
  have p := localKinetic_continuous.comp_continuousOn h
  exact p

theorem TrialDensity.kinetic_int (u : TrialDensity n) (hm : 0 < m) :
    IntegrableOn (densityKinetic m n) (Ioi 0) := by
  have i := ((u.norm.integrable.const_mul m).add u.coulomb).add
    (u.slope.integrable.abs.const_mul (π / 4))
  apply i.mono' ((u.kinetic_cont m).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have p := u.nonneg r hr
  have q := mul_nonneg hm.le p
  have y := localKinetic_range q (div_nonneg p (mem_Ioi.mp hr).le) (deriv n r)
  rw [densityKinetic, Real.norm_of_nonneg (q.trans y.1)]
  exact y.2

theorem TrialDensity.potential_int (u : TrialDensity n) (f : Fits m z V a) :
    IntegrableOn (fun r => V r * n r) (Ioi 0) := by
  have c : ContinuousOn n (Ioi 0) := fun _ hr =>
    (u.diff _ hr).continuousAt.continuousWithinAt
  apply (u.coulomb.integrable.const_mul z).mono'
    (((potential_continuous f.concave).mul c).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have p := u.nonneg r hr
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonpos (f.bounds _ hr).2, abs_of_nonneg p]
  have w : -V r ≤ z / r := by
    have i := f.bounds r hr
    rw [point, neg_div] at i
    exact neg_le.mp i.1
  exact (mul_le_mul_of_nonneg_right w p).trans_eq (by ring)

end Zitter.BoundElectron
