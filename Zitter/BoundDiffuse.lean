/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundObservable

/-!
# An exact family with nonzero source size and equal binding
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-
An analytic control for the rigidity test. The free scale is chosen so that
sqrt(m^2-E^2) = 1. The potential is finite at zero. Its enclosed charge increases
strictly from zero. Its spinor is distinguished from the point-charge reference
even though the two dimensionless energies are identical.
-/

namespace Diffuse

def den (k r : ℝ) : ℝ := (1 + k ^ 2) * r ^ 2 + 2 * r + 1
def mass (k : ℝ) := (1 + k ^ 2) / (2 * k)
def energy (k : ℝ) := (1 - k ^ 2) / (2 * k)
def potential (k r : ℝ) := -4 * k * (r + 1) / den k r

/-- Enclosed charge in units where it equals r^2 V'. -/
def enclosed (k r : ℝ) :=
  4 * k * r ^ 2 * ((1 + k ^ 2) * r ^ 2 + 2 * (1 + k ^ 2) * r + 1) / den k r ^ 2

def damping (k r : ℝ) := 4 * k ^ 2 * r / den k r
def profile (k r : ℝ) := exp (-r - ∫ t in (0 : ℝ)..r, damping k t)
def big (k r : ℝ) := r * (r + 1) * profile k r
def little (k r : ℝ) := k * r ^ 2 * profile k r

variable {k r : ℝ}

theorem den_pos (hk : 0 < k) (r : ℝ) : 0 < den k r := by
  unfold den
  by_cases h : r = 0
  · subst r; norm_num
  nlinarith [sq_nonneg (r + 1), mul_pos (sq_pos_of_pos hk) (sq_pos_of_ne_zero h)]

theorem source (hk : 0 < k) (hk' : k < 1) : Source (potential k) := by
  constructor
  · intro r hr s hs h
    change 0 < r at hr
    change 0 < s at hs
    rw [potential, potential, div_le_div_iff₀ (den_pos hk _) (den_pos hk _)]
    have hn : 0 ≤ 4 * k * (s - r) *
        ((1 + k ^ 2) * (r * s + r + s) + 1) := by
      have := sub_nonneg.mpr h
      positivity
    unfold den
    linarith
  · intro r hr s hs h
    change 0 < r at hr
    change 0 < s at hs
    change -r * potential k r ≤ -s * potential k s
    rw [potential, potential, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (den_pos hk _) (den_pos hk _)]
    have hn : 0 ≤ 4 * k * (s - r) *
        ((1 - k ^ 2) * r * s + r + s + 1) := by
      have := sub_nonneg.mpr h
      have : 0 < 1 - k ^ 2 := by nlinarith
      positivity
    unfold den
    linarith

theorem den_deriv (k r : ℝ) :
    HasDerivAt (den k) (2 * (1 + k ^ 2) * r + 2) r := by
  refine (((((hasDerivAt_id' r).pow 2).const_mul (1 + k ^ 2)).add
    ((hasDerivAt_id' r).const_mul 2)).add_const 1).congr_deriv ?_
  simp
  ring

theorem potential_deriv (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (potential k) (enclosed k r / r ^ 2) r := by
  refine ((((hasDerivAt_id' r).add_const 1).const_mul (-4 * k)).fun_div
    (den_deriv k r) (den_pos hk r).ne').congr_deriv ?_
  unfold enclosed
  have := den_pos hk r
  field_simp
  unfold den
  ring

theorem charge_deriv (hk : 0 < k) (r : ℝ) :
    HasDerivAt (enclosed k) (8 * k * r * ((1 + k ^ 2) * (1 - k ^ 2) * r ^ 3 +
      3 * (1 + k ^ 2) * r ^ 2 + 3 * (1 + k ^ 2) * r + 1) / den k r ^ 3) r := by
  have di := hasDerivAt_id' r
  have d := ((((di.pow 2).const_mul (1 + k ^ 2)).add
    (di.const_mul (2 * (1 + k ^ 2)))).add_const 1)
  refine (((((di.pow 2).const_mul (4 * k)).mul d)).fun_div
    ((den_deriv k r).pow 2) (pow_ne_zero 2 (den_pos hk r).ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have := den_pos hk r
  field_simp
  unfold den
  ring

theorem spread_charge (hk : 0 < k) (hk' : k < 1) :
    enclosed k 0 = 0 ∧ StrictMonoOn (enclosed k) (Ici 0) := by
  refine ⟨by simp [enclosed], ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun r _ => (charge_deriv hk r).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ici] at hr
  rw [(charge_deriv hk r).deriv]
  change 0 < r at hr
  have : 0 < 1 - k ^ 2 := by nlinarith
  have := den_pos hk r
  positivity

theorem profile_deriv (hk : 0 < k) (r : ℝ) :
    HasDerivAt (profile k) ((-1 - damping k r) * profile k r) r := by
  have c : Continuous (damping k) := by
    unfold damping
    exact (by fun_prop : Continuous (fun t : ℝ => 4 * k ^ 2 * t)).div
      (continuous_iff_continuousAt.mpr (fun t => (den_deriv k t).continuousAt))
      (fun t => (den_pos hk t).ne')
  have d : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, damping k t) (damping k r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine (((hasDerivAt_id' r).neg.sub d).exp).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply, profile]
  ring

/-- A genuine Cartesian solution follows from Radial.eigen for both spin directions. -/
theorem radial (hk : 0 < k) : Radial (mass k) (energy k) (potential k) (big k) (little k) := by
  constructor
  · intro r hr
    have di := hasDerivAt_id' r
    refine ((di.mul (di.add_const 1)).mul (profile_deriv hk r)).congr_deriv ?_
    simp only [Pi.mul_apply]
    unfold big little mass energy potential damping
    have := den_pos hk r
    field_simp
    ring
  · intro r hr
    refine ((((hasDerivAt_id' r).pow 2).const_mul k).mul
      (profile_deriv hk r)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    unfold big little mass energy potential damping
    have := den_pos hk r
    field_simp
    unfold den
    ring

theorem positive (k : ℝ) (hr : 0 < r) : 0 < big k r := by
  unfold big profile
  positivity

theorem orbit (k : ℝ) (hr : 0 < r) :
    little k r / big k r = k * r / (1 + r) := by
  unfold big little profile
  field_simp
  ring

end Diffuse

end Zitter.BoundElectron
