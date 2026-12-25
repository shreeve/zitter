/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTrialScalar

/-!
# A quadratic upper estimate for the level at a nearby mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m M z t r : ℝ} {V n : ℝ → ℝ} {a : Orbital}

theorem Fits.charge_ratio (f : Fits M z V a) (hr : 0 < r) :
    a.Q r / a.P r ∈ Icc (0 : ℝ) (ratio z) :=
  ⟨(f.angle_interior hr).1.le, (div_le_iff₀ (f.pos r hr)).mpr (f.lower _ hr).2⟩

/-- For any trial density and perturbed mass, the known exact plane at
that mass is bounded by the original scalar energy plus a quadratic. -/
theorem Fits.plane_bound (f : Fits M z V a) (u : TrialDensity n) (hm : 0 < m)
    (w : M = m + 2 * curvature m z * t) (hr : 0 < r) :
    densityKinetic M n r - densityError M a n r ≤
      densityKinetic m n r + 2 * curvature m z * t * trialScalar m z n r +
        curvature m z * t ^ 2 * n r := by
  have hz := f.charge
  have hu := f.subcritical
  have d := u.nonneg _ hr
  have c := u.choice hm hz hu hr
  let x := a.Q r / a.P r
  let y := trialRatio m z n r
  have p := curvature_loss hm hz hu d (div_nonneg d hr.le) c (f.charge_ratio hr)
  have q := localPlane_le (m * n r) (n r / r) (deriv n r)
    (show y ∈ Icc (0 : ℝ) 1 from ⟨c.1.1, c.1.2.trans (ratio_lt_one hz hu).le⟩)
  have j := mul_nonneg (mul_nonneg (curvature_pos hm hz hu).le d)
    (sq_nonneg (scalarPart x - scalarPart y - t))
  have e : localPlane (M * n r) (n r / r) (deriv n r) x =
      localPlane (m * n r) (n r / r) (deriv n r) x +
      2 * curvature m z * t * scalarPart x * n r := by
    rw [w]
    unfold localPlane scalarPart
    ring
  rw [densityError, sub_sub_cancel, densityKinetic, trialScalar]
  unfold x y at *
  linarith only [p, q, j, e]

/-- The exact angle yields equality against every trial density. -/
theorem Fits.plane_integral (f : Fits M z V a) (u : TrialDensity n) :
    (∫ r in Ioi (0 : ℝ), densityKinetic M n r - densityError M a n r + V r * n r) =
      a.E * ∫ r in Ioi (0 : ℝ), n r := by
  have p := u.kinetic_int f.mass
  have q := u.potential_int f
  have y := f.density_error u
  have e := y.2
  rw [densityEnergy, sub_mul, div_mul_cancel₀ _ u.live.ne', integral_add p q] at e
  have i : IntegrableOn (fun r => densityKinetic M n r - densityError M a n r) (Ioi 0) :=
    p.integrable.sub y.1
  rw [integral_add i q, integral_sub p y.1]
  linarith only [e]

theorem Fits.energy_parabola (f : Fits M z V a) (u : TrialDensity n) (hm : 0 < m)
    (w : M = m + 2 * curvature m z * t) :
    a.E ≤ densityEnergy m V n + 2 * curvature m z * t * trialMean m z n +
      curvature m z * t ^ 2 := by
  let C := curvature m z
  let D := fun r => densityKinetic M n r - densityError M a n r
  let A := fun r => densityKinetic m n r + V r * n r
  have i : IntegrableOn D (Ioi 0) :=
    (u.kinetic_int f.mass).integrable.sub (f.density_error u).1
  have v := u.potential_int f
  have j : IntegrableOn A (Ioi 0) := (u.kinetic_int hm).integrable.add v
  have y := (u.scalar_int hm f.charge f.subcritical).integrable.const_mul (2 * C * t)
  have l := u.norm.integrable.const_mul (C * t ^ 2)
  have b : IntegrableOn (fun r => A r + 2 * C * t * trialScalar m z n r) (Ioi 0) :=
    j.integrable.add y
  have h : (∫ r in Ioi (0 : ℝ), D r + V r * n r) ≤
      ∫ r in Ioi (0 : ℝ), A r + 2 * C * t * trialScalar m z n r + C * t ^ 2 * n r := by
    apply integral_mono_ae (i.integrable.add v) (b.integrable.add l)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [Pi.add_apply, D, A, C]
    linarith only [f.plane_bound u hm w hr]
  apply le_of_mul_le_mul_right _ u.live
  unfold D at h
  rw [f.plane_integral u, integral_add b l, integral_add j y, integral_const_mul,
    integral_const_mul] at h
  rw [add_mul, add_mul, densityEnergy, div_mul_cancel₀ _ u.live.ne',
    mul_assoc (2 * curvature m z * t), trialMean, div_mul_cancel₀ _ u.live.ne']
  exact h

end Zitter.BoundElectron
