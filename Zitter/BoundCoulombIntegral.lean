/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAllChannels

/-!
# Coulomb integrability throughout the subcritical range
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- If F'=A-B with B nonnegative, integrability of A and zero endpoint
limits force integrability of B, with the same integral. -/
theorem ray_partition {F A B : ℝ → ℝ} (l : Tendsto F (𝓝[>] 0) (𝓝 0))
    (u : Tendsto F atTop (𝓝 0)) (i : IntegrableOn A (Ioi 0))
    (v : ContinuousOn A (Ioi 0)) (b : ∀ r, 0 < r → 0 ≤ B r)
    (d : ∀ r, 0 < r → HasDerivAt F (A r - B r) r) :
    IntegrableOn B (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), B r) = ∫ r in Ioi (0 : ℝ), A r := by
  let G := fun x => if x = 0 then 0 else (∫ t in (0 : ℝ)..x, A t) - F x
  have e (r : ℝ) (hr : 0 < r) : G r = (∫ t in (0 : ℝ)..r, A t) - F r := by
    simp [G, hr.ne']
  have y (r : ℝ) (hr : 0 < r) : IntervalIntegrable A volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr (i.mono_set Ioc_subset_Ioi_self)
  have c : ContinuousWithinAt G (Ici 0) 0 := by
    have p := intervalIntegral.continuousOn_primitive_interval' (y 1 one_pos) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at p
    have k := p 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, intervalIntegral.integral_same] at k
    have j : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
          with x hx hx' using ⟨(mem_Ioi.mp hx).le, (mem_Iio.mp hx').le⟩))
    have a := (k.mono_left j).sub l
    rw [sub_zero] at a
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show G 0 = 0 by simp [G]]
    exact a.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (e x hx).symm)
  have j (r : ℝ) (hr : 0 < r) : HasDerivAt G (B r) r := by
    have k := intervalIntegral.integral_hasDerivAt_right (y _ hr)
      (v.stronglyMeasurableAtFilter isOpen_Ioi r hr) (v.continuousAt (lt_mem_nhds hr))
    refine ((k.sub (d r hr)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht using e t ht
  have n : Tendsto G atTop (𝓝 (∫ r in Ioi (0 : ℝ), A r)) := by
    have t := (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id).sub u
    rw [sub_zero] at t
    exact t.congr' ((eventually_gt_atTop 0).mono fun r hr => (e r hr).symm)
  have t := integrableOn_Ioi_deriv_of_nonneg c j b n
  exact ⟨t, by simpa only [show G 0 = 0 by simp [G], sub_zero] using
    integral_Ioi_of_hasDerivAt_of_tendsto c j t n⟩

variable {m z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.coulomb_int (f : Fits m z V a) :
    IntegrableOn (fun r => density a.P a.Q r / r) (Ioi 0) := by
  have a' : ContinuousOn (fun r => 2 * m * flow a.P a.Q r) (Ioi 0) :=
    fun _ hr => (continuousAt_const.mul (f.radial.flow_cont hr)).continuousWithinAt
  have i := (f.radial.flow_int f.localized).integrable.const_mul (2 * m)
  have l (r : ℝ) (hr : 0 < r) : 0 < 2 * balance a.P a.Q r / r := by
    have p := (mul_pos f.energy (density_positive (f.pos r hr) a.Q)).trans_le (f.local_balance hr)
    have t := pos_of_mul_pos_right p f.mass.le
    positivity
  have y := ray_partition (F := fun r => -density a.P a.Q r)
    (by simpa using f.regular.density_limits.1.neg)
    (by simpa using f.regular.density_limits.2.neg) i a' (fun r hr => (l r hr).le)
    (fun r hr => (f.radial.density_deriv hr).neg.congr_deriv (by ring))
  have c : ContinuousOn (fun r => density a.P a.Q r / r) (Ioi 0) := fun _ hr =>
    ((f.radial.density_cont hr).div continuousAt_id (mem_Ioi.mp hr).ne').continuousWithinAt
  apply (y.1.integrable.const_mul (m / (2 * a.E))).mono' (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [Real.norm_of_nonneg (div_nonneg (density_positive (f.pos _ hr) _).le hr.le)]
  have := f.energy
  field_simp
  linarith only [f.local_balance hr]

end Zitter.BoundElectron
