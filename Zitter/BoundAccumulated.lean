/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundInverse

/-!
# The accumulated departure from the mean Dirac scalar density
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- Scalar density in excess of its average fraction. -/
def scalarExcess (a : Orbital) (r : ℝ) :=
  balance a.P a.Q r - betaMean a.P a.Q * density a.P a.Q r

/-- Its radial primitive vanishes at both endpoints. -/
def accumulated (a : Orbital) (r : ℝ) :=
  ∫ t in (0 : ℝ)..r, scalarExcess a t

theorem Fits.excess_int (f : Fits m z V a) :
    IntegrableOn (scalarExcess a) (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), scalarExcess a r) = 0 := by
  have i := f.radial.balance_int f.localized
  have j := f.localized.norm.integrable.const_mul (betaMean a.P a.Q)
  refine ⟨i.integrable.sub j, ?_⟩
  unfold scalarExcess
  rw [integral_sub i j, integral_const_mul, ← weight, f.radial.mean_balance f.regular f.localized,
    sub_self]

theorem Fits.excess_interval (f : Fits m z V a) (hr : 0 < r) :
    IntervalIntegrable (scalarExcess a) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
    (f.excess_int.1.mono_set Ioc_subset_Ioi_self)

theorem Fits.accumulated_deriv (f : Fits m z V a) (hr : 0 < r) :
    HasDerivAt (accumulated a) (scalarExcess a r) r := by
  have c : ContinuousOn (scalarExcess a) (Ioi 0) := fun _ h =>
    ((f.radial.balance_cont h).sub
      (continuousAt_const.mul (f.radial.density_cont h))).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (f.excess_interval hr)
    (c.stronglyMeasurableAtFilter isOpen_Ioi r hr) (c.continuousAt (lt_mem_nhds hr))

theorem Fits.accumulated_left (f : Fits m z V a) :
    Tendsto (accumulated a) (𝓝[>] 0) (𝓝 0) := by
  have c := intervalIntegral.continuousOn_primitive_interval'
    (f.excess_interval one_pos) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at c
  have t : ContinuousWithinAt (accumulated a) (Icc 0 1) 0 :=
    c 0 ⟨le_rfl, zero_le_one⟩
  rw [ContinuousWithinAt, show accumulated a 0 = 0 by simp [accumulated]] at t
  apply t.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with x hx hx' using ⟨(mem_Ioi.mp hx).le, (mem_Iio.mp hx').le⟩))

theorem Fits.accumulated_right (f : Fits m z V a) :
    Tendsto (accumulated a) atTop (𝓝 0) := by
  have t := intervalIntegral_tendsto_integral_Ioi 0 f.excess_int.1 tendsto_id
  rw [f.excess_int.2] at t
  exact t

theorem Fits.accumulated_nonneg (f : Fits m z V a) (hr : 0 < r) : 0 ≤ accumulated a r := by
  have k := (f.radial.flow_order f.regular f.source f.concave f.pos f.energy f.bound).2
  have e (t : ℝ) (ht : 0 < t) : scalarExcess a t =
      (fraction a.P a.Q t - betaMean a.P a.Q) * density a.P a.Q t := by
    rw [sub_mul, fraction_scale (f.pos _ ht), scalarExcess]
  rcases le_total (betaMean a.P a.Q) (fraction a.P a.Q r) with h|h
  · refine from_left hr f.accumulated_left (fun _ ht => f.accumulated_deriv ht) ?_
    intro t ht i
    rw [e t ht]
    exact mul_nonneg (sub_nonneg.mpr (h.trans (k ht hr i))) (density_positive (f.pos _ ht) _).le
  refine from_right hr f.accumulated_right (fun _ ht => f.accumulated_deriv ht) ?_
  intro t i
  have ht := hr.trans_le i
  rw [e t ht]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((k hr ht i).trans h))
    (density_positive (f.pos _ ht) _).le

end Zitter.BoundElectron
