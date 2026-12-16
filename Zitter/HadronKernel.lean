/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorMoment

/-!
# A dispersive kernel for the electron magnetic moment

Here y = m²/t, the squared lepton mass over a positive spectral mass squared.
The usual leading-order hadronic vacuum polarization (HVP) dispersion
formula is a physical input. We study its kernel, normalized to tend to
one at large t. The same function follows from the massive-vector loop.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory

variable {y q r : ℝ}

def den (y r : ℝ) := 1-r + y*r^2

/-- The normalized HVP weight. The open endpoints avoid 0/0 at y = 0, r = 1. -/
def weight (y : ℝ) := ∫ r : ℝ in Ioo 0 1, 3*r^2*(1-r) / den y r

/-- The correction per unit y. Only used at strictly positive arguments.
Its integrand is not integrable at y = 0. -/
def correction (y : ℝ) := ∫ r : ℝ in Ioo 0 1, 3*r^4 / den y r

theorem den_pos (hy : 0 < y) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < den y r := by
  unfold den
  rcases hr.2.eq_or_lt with e|e
  · subst r; simpa
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (by positivity)

theorem den_pos' (hy : 0 ≤ y) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < den y r :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hr.2) (by positivity)

theorem correction_int (hy : 0 < y) :
    IntegrableOn (fun r => 3*r^4 / den y r) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (((by fun_prop : ContinuousOn (fun r : ℝ => 3*r^4) (Icc 0 1)).div
      (by unfold den; fun_prop : ContinuousOn (den y) (Icc 0 1))
      (fun _ hr => (den_pos hy hr).ne')).intervalIntegrable_of_Icc zero_le_one)

private theorem base_int : IntegrableOn (fun r : ℝ => 3*r^2) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((by fun_prop : Continuous (fun r : ℝ => 3*r^2)).intervalIntegrable _ _)

private theorem base_one : (∫ r : ℝ in Ioo 0 1, 3*r^2) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem integrand_range (hy : 0 ≤ y) (hr : r ∈ Ioo (0 : ℝ) 1) :
    3*r^2*(1-r) / den y r ∈ Icc 0 (3*r^2) := by
  have h := den_pos' hy hr
  refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le)) h.le,
    (div_le_iff₀ h).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem weight_int (hy : 0 ≤ y) :
    IntegrableOn (fun r => 3*r^2*(1-r) / den y r) (Ioo 0 1) := by
  have m : Measurable (fun r => 3*r^2*(1-r) / den y r) := by unfold den; fun_prop
  refine base_int.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_range hy hr).1]
  exact (integrand_range hy hr).2

theorem weight_zero : weight 0 = 1 := by
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) base_one
  intro r hr
  have h := sub_pos.mpr hr.2
  simp [den, h.ne']

theorem weight_range (hy : 0 ≤ y) : weight y ∈ Icc 0 1 := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioo fun _ hr => (integrand_range hy hr).1
  · exact (setIntegral_mono_on (weight_int hy) base_int measurableSet_Ioo
      fun _ hr => (integrand_range hy hr).2).trans_eq base_one

theorem weight_measurable : StronglyMeasurable weight := by
  have m : Measurable (fun p : ℝ × ℝ => 3*p.2^2*(1-p.2) / den p.1 p.2) := by
    unfold den; fun_prop
  exact m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 1))

theorem weight_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : ∀ᵐ y ∂μ, 0 ≤ y) :
    Integrable weight μ := by
  refine (integrable_const (1 : ℝ)).mono' weight_measurable.aestronglyMeasurable ?_
  filter_upwards [hs] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_range hy).1]
  exact (weight_range hy).2

/-- Exact bridge to the vector kernel, including the factor 3/2. -/
theorem weight_moment (hy : 0 < y) :
    weight y = 3/(2*y) * VectorMoment.moment (1/y) := by
  unfold weight VectorMoment.moment
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  have e : r^2 + 1/y*(1-r) = den y r / y := by unfold den; field_simp; ring
  dsimp only
  rw [e]
  have h := den_pos' hy.le hr
  field_simp

theorem weight_formula (hy : 0 < y) : weight y = 1 - y * correction y := by
  rw [← base_one, weight, correction, ← integral_const_mul,
    ← integral_sub base_int ((correction_int hy).const_mul y)]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  have h := den_pos' hy.le hr
  field_simp
  unfold den
  ring

/-- Magnitudes of the slopes of the two integrals, at positive arguments. -/
def weightSlope (q : ℝ) := ∫ r : ℝ in Ioo 0 1, 3*r^4*(1-r) / (den q r)^2

def correctionSlope (q : ℝ) := ∫ r : ℝ in Ioo 0 1, 3*r^6 / (den q r)^2

private theorem slope_int (hq : 0 < q) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun r => f r / (den q r)^2) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((hf.continuousOn.div (by unfold den; fun_prop : ContinuousOn (fun r => (den q r)^2)
      (Icc 0 1)) (fun _ hr => pow_ne_zero 2 (den_pos hq hr).ne')).intervalIntegrable_of_Icc
        zero_le_one)

/-- A supporting line through q. Its pointwise remainder contains (y-q)². -/
theorem lower_line (hy : 0 ≤ y) (hq : 0 < q) :
    weight q - (y-q)*weightSlope q ≤ weight y := by
  have i := slope_int hq (by fun_prop : Continuous (fun r : ℝ => 3*r^4*(1-r)))
  rw [weight, weightSlope, ← integral_const_mul,
    ← integral_sub (weight_int hq.le) (i.const_mul (y-q))]
  refine setIntegral_mono_on ((weight_int hq.le).sub (i.const_mul (y-q))) (weight_int hy)
    measurableSet_Ioo ?_
  intro r hr
  have hp := den_pos' hy hr
  have h := den_pos' hq.le hr
  have t := mul_nonneg (mul_nonneg (show 0 ≤ (3 : ℝ)*r^6 by positivity)
    (sub_nonneg.mpr hr.2.le)) (sq_nonneg (y-q))
  field_simp
  unfold den
  linarith

/-- A quadratic majorant touching at 0 and q with matched slope at q. -/
theorem upper_parabola (hy : 0 ≤ y) (hq : 0 < q) :
    weight y ≤ 1 - y*correction q + (y^2-q*y)*correctionSlope q := by
  have i := slope_int hq (by fun_prop : Continuous (fun r : ℝ => 3*r^6))
  have j := (correction_int hq).const_mul y
  have k := i.const_mul (y^2-q*y)
  rw [← base_one, correction, correctionSlope, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub base_int j, ← integral_add (base_int.sub' j) k]
  refine setIntegral_mono_on (weight_int hy) ((base_int.sub' j).add k) measurableSet_Ioo ?_
  intro r hr
  have hp := den_pos' hy hr
  have h := den_pos' hq.le hr
  have t : 0 ≤ 3*r^8*y*(y-q)^2 := by positivity
  field_simp
  unfold den
  linarith

/-- Continuity includes the infinite-mass endpoint. -/
theorem weight_continuous : ContinuousOn weight (Ici 0) := by
  let f (u r : ℝ) := 3*r^2*(1-r) / den u r
  refine continuousOn_of_dominated (F := f) (bound := fun r => 3*r^2)
    (fun u _ => (show Measurable (f u) by unfold f den; fun_prop).aestronglyMeasurable)
    ?_ base_int ?_
  · intro u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_range hu hr).1]
    exact (integrand_range hu hr).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact continuousOn_const.div (show ContinuousOn (fun u => den u r) (Ici 0) by
      unfold den; fun_prop) (fun _ hu => (den_pos' hu hr).ne')

end Zitter.Hadronic
