/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMassSensitivity

/-!
# A strict finite-change bound for energy shifts and its exact remainder
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z t : ℝ} {V W : ℝ → ℝ} {a b : Orbital} {n : ℝ → ℝ}

/-- The first-order field shift evaluated in the unperturbed density. -/
def fieldShift (V W n : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), (W r - V r) * n r) / ∫ r in Ioi (0 : ℝ), n r

theorem TrialDensity.field (u : TrialDensity n) (f : Fits m z V a) (g : Fits m t W b) :
    IntegrableOn (fun r => (W r - V r) * n r) (Ioi 0) ∧
    densityEnergy m W n = densityEnergy m V n + fieldShift V W n := by
  have i := u.potential_int f
  have j := u.potential_int g
  have h := u.kinetic_int f.mass
  constructor
  · simp only [sub_mul]
    exact j.integrable.sub i
  rw [densityEnergy, densityEnergy, fieldShift, integral_add h j, integral_add h i]
  simp only [sub_mul]
  rw [integral_sub j i]
  ring

/-- The error of the tangent equals the integral of an explicitly
positive coefficient times a squared tangent of the angle difference. -/
theorem Fits.field_remainder (f : Fits m z V a) (g : Fits m t W b) :
    let R := fun r => angleCoefficient m W V b a r * angleGap b a r ^ 2
    IntegrableOn R (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), R r) =
      (a.E + fieldShift V W (density a.P a.Q) - b.E) * weight a.P a.Q := by
  let A := fun r => (a.E - b.E) * density a.P a.Q r + (W r - V r) * density a.P a.Q r
  have p := f.localized.norm.integrable.const_mul (a.E - b.E)
  have q := (f.trial.field f g).1
  have i : IntegrableOn A (Ioi 0) := p.add q
  have n : ContinuousOn (density a.P a.Q) (Ioi 0) := fun _ hr =>
    (f.radial.density_cont hr).continuousWithinAt
  have j : ContinuousOn A (Ioi 0) := (continuousOn_const.mul n).add
    (((potential_continuous g.concave).sub (potential_continuous f.concave)).mul n)
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt (angleFlux b a)
      (A r - angleCoefficient m W V b a r * angleGap b a r ^ 2) r := by
    exact (g.angle_flux f hr).congr_deriv (by unfold A; ring)
  have x := ray_partition
    (g.angle_limit f (l := 𝓝[>] 0) self_mem_nhdsWithin f.regular.density_limits.1)
    (g.angle_limit f (eventually_gt_atTop 0) f.regular.density_limits.2)
    i j (fun _ hr => mul_nonneg (g.angle_pos f hr).le (sq_nonneg (angleGap b a _))) d
  refine ⟨x.1, x.2.trans ?_⟩
  unfold A
  rw [integral_add p q, integral_const_mul, fieldShift, ← weight, sub_mul, sub_mul, add_mul,
    div_mul_cancel₀ _ (f.radial.weight_pos f.regular f.localized).ne']
  ring

/-- The usual first-order field shift is a strict upper bound at any finite
change between distinct positive spherical sources. -/
theorem strict_field_shift (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1) (h : μ ≠ ν) :
    (orbital ν m).E - (orbital μ m).E <
      fieldShift (shells μ) (shells ν) (density (orbital μ m).P (orbital μ m).Q) := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm hz' hu'
  have i := no_common_minimizer μ ν hm hz hu hz' hu' h f.trial f.density_exact
  rw [(f.trial.field f g).2, f.density_exact] at i
  linarith only [i]

end Zitter.BoundElectron
