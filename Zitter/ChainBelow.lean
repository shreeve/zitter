/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainContinuity

/-!
# Two inverse moments below production

A one-sided bound uses the area of the pair cut. On the other
side the secant line for the kernel also requires its first moment.
The resulting bounds are uniform over the allowed squared masses.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d v : ℝ}

theorem inactive_upper (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h : d / 4 ≤ v) :
    hilbert (pair d) v ≤ -(d/5)/v := by
  have i := inactive hd hv h
  have j := (continuous_pair d).continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := d / 4)
  rw [i.2,← support_area hd,← integral_neg,← integral_div]
  refine integral_mono_ae i.1 (j.neg.div_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (off_point v)] with t ht l
  change pair d t / (t-v) ≤ -pair d t / v
  rw [← neg_sub v t,div_neg,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (pair_nonneg hd.1 ht.1)
    (sub_pos.mpr (lt_of_le_of_ne (ht.2.trans h) l)) (sub_le_self _ ht.1)

theorem support_first (hd : d ∈ Ioc (0 : ℝ) 1) :
    (∫ t in Icc (0 : ℝ) (d / 4), pair d t * t) = 3*d^2/140 := by
  rw [speed_integral hd.1]
  have e : (∫ z in (0:ℝ)..1, d*z/2 * (pair d (d*(1-z^2)/4) * (d*(1-z^2)/4))) =
      ∫ z in (0:ℝ)..1, d^2/16 * (3*z^2 - 4*z^4 + z^6) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    rw [pair,speed_at hd.1 hz.1]
    ring
  have i (c : ℝ) (n : ℕ) := (show Continuous (fun z : ℝ => c*z^n) by
    fun_prop).intervalIntegrable (μ := volume) 0 1
  rw [e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((i 3 2).sub (i 4 4)) (intervalIntegral.intervalIntegrable_pow _),
    intervalIntegral.integral_sub (i 3 2) (i 4 4),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  norm_num
  ring

theorem inactive_secant (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : d / 4 < v) :
    -(d/5)/v - (3*d^2/140)/(v*(v-d / 4)) ≤ hilbert (pair d) v := by
  have i := inactive hd hv h.le
  have j := (continuous_pair d).continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := d / 4)
  have k := ((continuous_pair d).mul continuous_id').continuousOn.integrableOn_Icc
    (μ := volume) (a := 0) (b := d / 4)
  have j' : IntegrableOn (fun t => -pair d t / v) (Icc 0 (d / 4)) := j.neg.div_const v
  have k' : IntegrableOn (fun t => pair d t * t / (v*(v-d / 4))) (Icc 0 (d / 4)) :=
    k.div_const _
  rw [i.2,← support_area hd,← support_first hd,← integral_neg,← integral_div,← integral_div,
    ← integral_sub j' k']
  refine integral_mono_ae (j'.sub k') i.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change -pair d t / v - pair d t * t / (v*(v-d / 4)) ≤ pair d t / (t-v)
  have a := hv.1
  have b := sub_pos.mpr h
  have c := sub_pos.mpr (ht.2.trans_lt h)
  have p := pair_nonneg hd.1 ht.1
  rw [← neg_sub v t,div_neg]
  have l := div_le_div_of_nonneg_left (mul_nonneg p ht.1) (mul_pos a b)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 v) a.le)
  refine (sub_le_sub_left l _).trans_eq ?_
  field_simp
  ring

/-- The real boundary value diverges to the right at v = 0. -/
theorem real_top (hd : d ∈ Ioc (0 : ℝ) 1) :
    Tendsto (hilbert (pair d)) (𝓝[>] 0) atTop := by
  have h := hd.1
  have s : Tendsto (speed d) (𝓝[>] 0) (𝓝 1) := by
    rw [← show speed d 0 = 1 by simp [speed]]
    exact (show Continuous (speed d) by unfold speed; fun_prop).continuousAt.continuousWithinAt
  have e : Tendsto (fun x => 1-speed d x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using s.const_sub 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (speed_lt_one h hx)
  have w : Tendsto (fun x => wave (speed d x)) (𝓝[>] 0) atTop := by
    simp only [wave,div_eq_mul_inv]
    exact tendsto_log_atTop.comp ((s.const_add 1).pos_mul_atTop
      (by norm_num) (tendsto_inv_nhdsGT_zero.comp e))
  have p : Tendsto (pair d) (𝓝[>] 0) (𝓝 1) := by
    rw [← (pair_ends h).1]
    exact (continuous_pair d).continuousAt.continuousWithinAt
  refine (((s.pow 2).sub_const (8/3)).add_atTop (p.pos_mul_atTop one_pos w)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 4 by positivity)] with x hx
  exact (active hd hx).symm

end Cut

end Zitter.BubbleChain
