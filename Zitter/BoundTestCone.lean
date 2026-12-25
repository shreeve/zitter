/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTestDensity

/-!
# Feasible magnetic lower estimates from the same trial curves
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {Y : ℝ → ℝ} {m z : ℝ}

theorem CountCurve.test_integral (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    IntegrableOn (testDensity m Y) (Ioi 0) ∧
      0 < (∫ r in Ioi (0 : ℝ), testDensity m Y r) ∧
      Tendsto (fun r => r * testDensity m Y r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r => r * testDensity m Y r) atTop (𝓝 0) := by
  obtain ⟨K, c, p, q, h⟩ := u.test_outer hm hz hu
  have i : IntegrableOn (testDensity m Y) (Ioi 0) := by
    have j := (power_int (s := 0) (by norm_num) (mul_pos two_pos hm)).integrable.const_mul
      (exp (2 * m))
    have k := (power_int (s := 2) (by norm_num) q).integrable.const_mul K
    have a : ContinuousOn (testDensity m Y) (Ioi 0) :=
      fun _ hr => (u.test_density_deriv m hr).continuousAt.continuousWithinAt
    apply (j.add k).mono' (a.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (show 0 ≤ testDensity m Y r from (exp_pos _).le),
      Pi.add_apply, Real.rpow_zero, one_mul, Real.rpow_two]
    rcases le_total r 1 with l|l
    · exact le_add_of_le_of_nonneg (u.test_inner hm hz hu hr l) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (h _ l)
  refine ⟨i, ?_, ?_, ?_⟩
  · apply (integral_pos_iff_support_of_nonneg
      (fun r => (show 0 < testDensity m Y r from exp_pos _).le) i).mpr
    have e : Function.support (testDensity m Y) = univ :=
      eq_univ_of_forall (fun _ => (exp_pos _).ne')
    rw [e, Measure.restrict_apply_univ]
    exact Measure.measure_pos_of_mem_nhds volume (x := 1) (lt_mem_nhds one_pos)
  · have j := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, id_eq] using j.const_mul (exp (2 * m)) :
        Tendsto (fun r => exp (2 * m) * r) (𝓝[>] 0) (𝓝 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using
        mul_nonneg (mem_Ioi.mp hr).le (exp_pos _).le
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with r hr l
    have w := (u.test_inner hm hz hu hr (mem_Iio.mp l).le).trans
      (mul_le_of_le_one_right (exp_pos _).le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mem_Ioi.mp hr).le)))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right w (mem_Ioi.mp hr).le
  have v := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 _ q).const_mul K
  rw [mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr using mul_nonneg hr.le (exp_pos _).le
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (mul_le_mul_of_nonneg_left (h _ hr) (one_pos.trans_le hr).le).trans_eq ?_
  norm_num
  ring

/-- The integral formula for the trial law gives a feasible point of the
cone problem on the full ray. There is no endpoint cutoff. -/
theorem CountCurve.test_cone (u : CountCurve z Y) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    ConeDensity m (testLaw m Y) (fun r => testCos Y r * testLaw m Y r)
      (fun r => testSin Y r * testLaw m Y r) := by
  obtain ⟨i, p, a, b⟩ := u.test_integral hm hz hu
  have j : IntegrableOn (testLaw m Y) (Ioi 0) := i.integrable.div_const _
  have s (r : ℝ) : 0 ≤ testLaw m Y r := (div_pos (exp_pos _) p).le
  refine ⟨j, ?_, ?_, fun r _ => s r, ?_, ?_, ?_, ?_⟩
  · unfold testLaw
    rw [integral_div, div_self p.ne']
  · have c : ContinuousOn (testCos Y) (Ioi 0) := fun r hr =>
      (u.test_derivs hr).2.1.continuousAt.continuousWithinAt
    apply j.integrable.mono'
      ((c.aestronglyMeasurable measurableSet_Ioi).mul j.integrable.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have k := (u.test_values hz hu hr).2.2.1
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg
      ((root_pos hz hu).le.trans k.1) (s r))]
    exact mul_le_of_le_one_left (s r) k.2
  · intro r _
    rw [mul_pow, mul_pow, ← add_mul, add_comm, test_circle, one_mul]
  · intro r hr
    refine ((u.test_density_deriv m hr).div_const _).congr_deriv ?_
    unfold testLogSlope testLaw
    ring
  · simpa only [testLaw, ← mul_div_assoc, zero_div] using a.div_const
      (∫ r in Ioi (0 : ℝ), testDensity m Y r)
  simpa only [testLaw, ← mul_div_assoc, zero_div] using b.div_const
    (∫ r in Ioi (0 : ℝ), testDensity m Y r)

end Zitter.BoundElectron
