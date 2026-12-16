/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapKernel

/-!
# The regular initial solution for an angular running kernel

For the effective coefficient a(x) in the max prescription
the mass equation has the factor d = a - x a' multiplying
the integral of y M(y)/(y + M(y)^2) divided by x^2.
Insert a temporary floor at 1/4, solve by contraction and
remove the floor even at zero. No approximation to M is used.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {M N d : ℝ → ℝ} {D L x : ℝ}

private def regular (M : ℝ → ℝ) (x : ℝ) := M x / max (x + M x ^ 2) 0.25

private def average (M : ℝ → ℝ) (x : ℝ) :=
  ∫ v in (0 : ℝ)..1, v * regular M (x * v)

private theorem reg_cont (hm : Continuous M) : Continuous (regular M) :=
  hm.div (by fun_prop)
    (fun _ => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.25) (le_max_right _ _)).ne')

private theorem avg_cont (hm : Continuous M) : Continuous (average M) := by
  have hc := reg_cont hm
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t => t * regular M (u * t)) (by unfold Function.uncurry; fun_prop) _ _

private theorem avg_bound (M : ℝ → ℝ) (hx : 0 ≤ x) : |average M x| ≤ 2 := by
  have hs (v : ℝ) (hv : v ∈ Ι (0 : ℝ) 1) : ‖v * regular M (x * v)‖ ≤ 2 := by
    rw [uIoc_of_le zero_le_one] at hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv.1]
    have h := gap_driver_size (d := 0.5) (a := 1) (by norm_num) (by norm_num)
      (mul_nonneg hx hv.1.le) (M (x * v))
    norm_num [neg_div] at h
    refine (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans ?_
    norm_num [regular]
    exact h
  simpa [average] using intervalIntegral.norm_integral_le_of_norm_le_const hs

private theorem avg_lipschitz (hm : Continuous M) (hn : Continuous N) (hx : 0 ≤ x)
    (h : ∀ s ∈ Icc 0 x, |M s - N s| ≤ D) :
    |average M x - average N x| ≤ 12 * D := by
  have hM := reg_cont hm
  have hN := reg_cont hn
  have hi : Continuous (fun v => v * regular M (x * v)) := by fun_prop
  have hj : Continuous (fun v => v * regular N (x * v)) := by fun_prop
  unfold average
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  have hs (v : ℝ) (hv : v ∈ Ι (0 : ℝ) 1) :
      ‖v * regular M (x * v) - v * regular N (x * v)‖ ≤ 12 * D := by
    rw [uIoc_of_le zero_le_one] at hv
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hv.1]
    have he : x * v ∈ Icc 0 x := ⟨mul_nonneg hx hv.1.le, mul_le_of_le_one_right hx hv.2⟩
    have hh := gap_driver_bound (d := 0.25) (a := 1) (by norm_num) (by norm_num)
      he.1 (M (x * v)) (N (x * v))
    rw [neg_mul, neg_mul, one_mul, one_mul, neg_div, neg_div, neg_sub_neg, abs_sub_comm] at hh
    refine (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans (hh.trans ?_)
    norm_num
    linarith [h _ he]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hs

private theorem weighted_average (M : ℝ → ℝ) (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, t * regular M t) = x ^ 2 * average M x := by
  have hi := intervalIntegral.integral_comp_mul_left
    (fun t => t * regular M t) hx.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hi
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at hi
  unfold average
  rw [inv_mul_eq_div, eq_div_iff hx.ne'] at hi
  linear_combination -hi

/-- Regular branch for a continuous effective coefficient on a finite interval.
The stronger bound below x = 1 controls the initial ratio for the later
comparison. The solution may change sign beyond that first unit. -/
theorem screen_initial (hl : 1 ≤ L) (cd : ContinuousOn d (Icc 0 L))
    (hd : ∀ t ∈ Icc 0 L, |d t| ≤ 1) (hs : ∀ t ∈ Icc 0 1, |d t| ≤ 0.025) :
    ∃ M J : ℝ → ℝ, Continuous M ∧ Continuous J ∧ M 0 = 1 ∧ J 0 = 0 ∧
      (∀ t ∈ Icc 0 1, 0.95 ≤ M t) ∧ J 1 ≤ 2 ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt M (-d x * J x / x ^ 2) x) ∧
      ∀ x ∈ Ioo 0 L, HasDerivAt J (x * M x / (x + M x ^ 2)) x := by
  have hp : 0 < L := by linarith
  let b := IccExtend hp.le (fun x : Icc 0 L => d x)
  have cb : Continuous b :=
    (continuousOn_iff_continuous_domRestrict.mp cd).comp continuous_projIcc
  have eb (x : ℝ) (hx : x ∈ Icc 0 L) : b x = d x := IccExtend_of_mem _ _ hx
  let F (M : ℝ → ℝ) (x : ℝ) := -b x * average M x
  have cf (M : ℝ → ℝ) (hm : Continuous M) : Continuous (F M) := cb.neg.mul (avg_cont hm)
  obtain ⟨M, hm, he⟩ := causal_volterra (F := F) (c := 24) hp cf (by
    intro Y Z hy hz D hD t ht h
    unfold F
    rw [← mul_sub, abs_mul, abs_neg, eb _ ht]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hd _ ht)).trans ?_
    rw [show (24 : ℝ) / 2 = 12 by norm_num]
    exact avg_lipschitz hy hz ht.1 (fun s hs' => (h s hs').trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hs'.2])) hD)))
  have ha (t : ℝ) (ht : t ∈ Icc 0 1) : 0.95 ≤ M t := by
    have hb (s : ℝ) (hx : s ∈ Ι (0 : ℝ) t) : ‖F M s‖ ≤ 0.05 := by
      rw [uIoc_of_le ht.1] at hx
      have hx' : s ∈ Icc 0 1 := ⟨hx.1.le, hx.2.trans ht.2⟩
      unfold F
      rw [Real.norm_eq_abs, abs_mul, abs_neg, eb _ ⟨hx'.1, hx'.2.trans hl⟩]
      exact (mul_le_mul (hs _ hx') (avg_bound _ hx.1.le) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hh
    rw [he t ⟨ht.1, ht.2.trans hl⟩]
    linarith [(abs_le.mp hh).1, ht.2]
  let G (x : ℝ) := x * regular M x
  have cg : Continuous G := continuous_id.mul (reg_cont hm)
  let J (x : ℝ) := ∫ t in (0 : ℝ)..x, G t
  have cj : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ => G) (by unfold Function.uncurry; exact cg.comp continuous_snd) continuous_id
  refine ⟨M, J, hm, cj, by simpa using he 0 ⟨le_rfl, hp.le⟩, by simp [J], ha, ?_, ?_, ?_⟩
  · unfold J G
    rw [weighted_average _ zero_lt_one, one_pow, one_mul]
    exact (le_abs_self _).trans (avg_bound _ zero_le_one)
  · intro x hx
    have hc := cf _ hm
    have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine ((hh.const_add 1).congr_deriv ?_).congr_of_eventuallyEq ?_
    · have h := hx.1
      unfold F J G
      rw [eb _ (Ioo_subset_Icc_self hx), weighted_average _ h]
      field_simp
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using he _ (Ioo_subset_Icc_self ht)
  · intro x hx
    have hr : 0.25 ≤ x + M x ^ 2 := by
      rcases le_total x 1 with h | h
      · nlinarith [hx.1, ha x ⟨hx.1.le, h⟩]
      · linarith [sq_nonneg (M x)]
    refine (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 x)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).congr_deriv ?_
    unfold G regular
    rw [max_eq_left hr, mul_div_assoc]

end Zitter.MassScale
