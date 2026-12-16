/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainActive

/-!
# The real polarization below pair production

The cut vanishes while its real part remains negative. A threshold
bound and a finite-difference estimate will control the contribution
of heavier leptons to the phase of the lighter ones.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d v u B : ℝ}

/-- Below production the real part is an ordinary Cauchy integral.
At the endpoint the square-root singularity is still integrable. -/
theorem inactive (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 ≤ v) :
    IntegrableOn (fun t => pair d t / (t-v)) (Icc 0 (d / 4)) ∧
    hilbert (pair d) v = ∫ t in Icc (0 : ℝ) (d / 4), pair d t / (t-v) := by
  have i := (quotient_int hd.1 (Ioo_subset_Icc_self hv)).mono_set
    (Icc_subset_Icc le_rfl (show d / 4 ≤ 1 by linarith [hd.2]))
  unfold quotient at i
  have e := support_real hd hv
  simp only [quotient,(pair_ends hd.1).2 _ h,sub_zero,zero_mul,add_zero] at i e
  exact ⟨i,e⟩

theorem inactive_nonpos (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 ≤ v) :
    hilbert (pair d) v ≤ 0 := by
  rw [(inactive hd hv h).2]
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact div_nonpos_of_nonneg_of_nonpos (pair_nonneg hd.1 hu.1) (sub_nonpos.mpr (hu.2.trans h))

/-- Uniform down to threshold. -/
theorem inactive_floor (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 ≤ v) :
    -(8/3 : ℝ) ≤ hilbert (pair d) v := by
  let p (z : ℝ) := d*(1-z^2)/4
  have a := hd.1
  have e (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      z^2-3 ≤ d*z/2 * (pair d (p z) / (p z-v)) ∧
        d*z/2 * (pair d (p z) / (p z-v)) ≤ 0 := by
    have t := hz.1
    have y : p z-v < 0 := by unfold p; nlinarith [mul_pos a (sq_pos_of_pos t)]
    have l : z^2 ≤ 1 := pow_le_one₀ t.le hz.2.le
    have b : 0 ≤ p z := by unfold p; exact div_nonneg (mul_nonneg a.le (by linarith)) (by norm_num)
    refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonneg_of_nonpos (pair_nonneg a b) y.le)⟩
    rw [← mul_div_assoc,le_div_iff_of_neg y,pair,show speed d (p z) = z from speed_at a t.le]
    unfold p
    have hz3 : 0 ≤ 3-z^2 := by linarith
    linear_combination (3-z^2) * h
  have g := (show Continuous (fun z : ℝ => z^2-3) by fun_prop).continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := 1)
  have j : IntegrableOn (fun z => d*z/2 * (pair d (p z) / (p z-v))) (Icc 0 1) := by
    refine g.neg.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have q := (continuous_pair d).measurable
      unfold p
      fun_prop
    filter_upwards [interior_ae] with z hz
    exact (Real.norm_of_nonpos (e z hz).2).trans_le (neg_le_neg (e z hz).1)
  have r : (∫ z in Icc (0 : ℝ) 1, z^2 - 3) = -(8/3:ℝ) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow _)
        intervalIntegrable_const,
      integral_pow,intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  rw [(inactive hd hv h).2,speed_integral a,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← r]
  apply integral_mono_ae g j
  filter_upwards [interior_ae] with z hz
  exact (e z hz).1

theorem support_area (hd : d ∈ Ioc (0 : ℝ) 1) :
    (∫ t in Icc (0 : ℝ) (d / 4), pair d t) = d/5 := by
  have p : 0 ≤ d / 4 := by linarith [hd.1]
  have q : d / 4 ≤ 1 := by linarith [hd.2]
  have i := (continuous_pair d).intervalIntegrable (μ := volume)
  have a : (∫ t in d / 4..1, pair d t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [uIcc_of_le q] at ht
    exact (pair_ends hd.1).2 _ ht.1
  rw [← pair_area hd,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le p,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (d / 4)) (i _ 1),a,add_zero]

/-- Far from threshold use the exact area of the pair density. -/
theorem inactive_tail (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 < v) :
    -(d/5)/(v-d / 4) ≤ hilbert (pair d) v := by
  have i := inactive hd hv h.le
  have j := (continuous_pair d).continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := d / 4)
  rw [i.2,← support_area hd,← integral_neg,← integral_div]
  refine integral_mono_ae (j.neg.div_const _) i.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change -pair d t / (v-d / 4) ≤ pair d t / (t-v)
  rw [neg_div,← neg_div_neg_eq (pair d t) (t-v),neg_sub,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (pair_nonneg hd.1 ht.1) (sub_pos.mpr h)
    (sub_le_sub_left ht.2 v)

/-- Finite-difference version of the derivative bound, with all
denominators separated from the support. -/
theorem inactive_step (hd : d ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 < u) (le : u ≤ v) :
    hilbert (pair d) v - hilbert (pair d) u ≤
      (v-u) / ((u-d / 4)*(v-d / 4)) * (d/5) := by
  have p := inactive hd hu h.le
  have q := inactive hd hv (h.le.trans le)
  have j := (continuous_pair d).continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := d / 4)
  rw [q.2,p.2,← integral_sub q.1 p.1,← support_area hd,← integral_const_mul]
  refine integral_mono_ae (q.1.sub p.1) (j.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have a := sub_pos.mpr (ht.2.trans_lt h)
  have b := sub_pos.mpr ((ht.2.trans_lt h).trans_le le)
  have c := sub_pos.mpr h
  have e := sub_pos.mpr (h.trans_le le)
  change pair d t / (t-v) - pair d t / (t-u) ≤ _ * pair d t
  rw [show pair d t / (t-v) - pair d t / (t-u) =
    (v-u) / ((u-t)*(v-t)) * pair d t by
      rw [← neg_sub v t,← neg_sub u t]
      field_simp
      ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sub_nonneg.mpr le)
    (mul_pos c e) (mul_le_mul (sub_le_sub_left ht.2 u) (sub_le_sub_left ht.2 v) e.le a.le))
    (pair_nonneg hd.1 ht.1)

end Cut

end Zitter.BubbleChain
