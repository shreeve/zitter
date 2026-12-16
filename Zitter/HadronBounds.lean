/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronKernel

/-!
# What three spectral moments determine

Normalize the leading spectral moment to make a probability measure on y = m²/t.
The two remaining inputs are its mean a and its second moment a*c. We require
no threshold or upper cutoff. Bounds follow from integrating a line and a
quadratic. See also the Stieltjes and Padé bounds on vacuum polarization.
-/

noncomputable section
namespace Zitter.Hadronic
open Set MeasureTheory

/-- Conditions on the normalized positive spectrum. No HVP measurement enters. -/
structure Moments (μ : Measure ℝ) (a c : ℝ) : Prop where
  positive : 0 < a
  support : ∀ᵐ y ∂μ, 0 ≤ y
  finite : Integrable (fun y => y^2) μ
  first : (∫ y, y ∂μ) = a
  second : (∫ y, y^2 ∂μ) = a*c

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ}

theorem Moments.linear (h : Moments μ a c) : Integrable (fun y => y) μ := by
  refine (h.finite.add (integrable_const (1 : ℝ))).mono'
    measurable_id.aestronglyMeasurable ?_
  filter_upwards [h.support] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy]
  change y ≤ y^2 + 1
  nlinarith [sq_nonneg (y-1)]

theorem Moments.ordered (h : Moments μ a c) : a ≤ c := by
  have s : ∫ y, 2*a*y - a^2 ∂μ ≤ ∫ y, y^2 ∂μ := by
    apply integral_mono ((h.linear.const_mul (2*a)).sub' (integrable_const _)) h.finite
    intro y
    nlinarith [sq_nonneg (y-a)]
  rw [integral_sub (h.linear.const_mul _) (integrable_const _), integral_const_mul, h.first,
    h.second, integral_const, probReal_univ, one_smul] at s
  exact le_of_mul_le_mul_left (by linarith : a*a ≤ a*c) h.positive

/-- Exact three-moment bounds on the normalized HVP. -/
theorem three_moments (h : Moments μ a c) :
    (∫ y, weight y ∂μ) ∈ Icc (1 - a*correction a) (1 - a*correction c) := by
  have ha := h.positive
  have hc := ha.trans_le h.ordered
  have iw := weight_integrable h.support
  constructor
  · have j := (h.linear.sub' (integrable_const a)).mul_const (weightSlope a)
    have t : (∫ y, weight a - (y-a)*weightSlope a ∂μ) ≤ ∫ y, weight y ∂μ := by
      refine integral_mono_ae ((integrable_const _).sub' j) iw ?_
      filter_upwards [h.support] with y hy using lower_line hy ha
    rw [integral_sub (integrable_const _) j, integral_mul_const,
      integral_sub h.linear (integrable_const _), h.first, integral_const, integral_const,
      probReal_univ, one_smul, one_smul, sub_self, zero_mul, sub_zero, weight_formula ha] at t
    exact t
  · have j := h.linear.mul_const (correction c)
    have k := (h.finite.sub' (h.linear.const_mul c)).mul_const (correctionSlope c)
    have t : (∫ y, weight y ∂μ) ≤
        ∫ y, 1 - y*correction c + (y^2-c*y)*correctionSlope c ∂μ := by
      refine integral_mono_ae iw (((integrable_const _).sub' j).add k) ?_
      filter_upwards [h.support] with y hy using upper_parabola hy hc
    rw [integral_add ((integrable_const _).sub' j) k, integral_sub (integrable_const _) j,
      integral_mul_const, integral_mul_const, integral_sub h.finite (h.linear.const_mul c),
      integral_const_mul, h.first, h.second, integral_const, probReal_univ, one_smul] at t
    linarith

/-- A two-line spectrum gives exact averages, with no regularity needed on f. -/
theorem two_atoms (x z : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, y = x ∨ y = z) ∧
    (∀ f : ℝ → ℝ, Integrable f ν) ∧
    ∀ f : ℝ → ℝ, (∫ y, f y ∂ν) = (1-p)*f x + p*f z := by
  have hl := sub_nonneg.mpr hp.2
  have i (f : ℝ → ℝ) (t w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac t) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (1-p) • Measure.dirac x + ENNReal.ofReal p • Measure.dirac z,
    ⟨?_⟩, ae_add_measure_iff.mpr ⟨?_, ?_⟩, fun f => (i f _ _).add_measure (i f _ _), ?_⟩
  · simp [← ENNReal.ofReal_add hl hp.1]
  · exact Measure.ae_smul_measure (by simp) _
  · exact Measure.ae_smul_measure (by simp) _
  · intro f
    rw [integral_add_measure (i f _ _) (i f _ _)]
    simp [ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal hp.1]

/-- The upper bound is sharp on the closed half-line. The atom at y = 0
represents a limit at infinite spectral mass. -/
theorem upper_attained (ha : 0 < a) (hac : a ≤ c) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Moments ν a c ∧
      (∫ y, weight y ∂ν) = 1 - a*correction c := by
  have hc := ha.trans_le hac
  obtain ⟨ν, hν, hs, hi, he⟩ := two_atoms 0 c
    (p := a/c) ⟨by positivity, (div_le_one hc).mpr hac⟩
  refine ⟨ν,hν,⟨ha,?_,hi _,?_,?_⟩,?_⟩
  · filter_upwards [hs] with y hy
    rcases hy with rfl | rfl <;> simp_all only [le_refl, le_of_lt]
  · rw [he]; field_simp; ring
  · rw [he]; field_simp; ring
  · rw [he, weight_zero, weight_formula hc]
    field_simp
    ring

/-- Non-vacuity and a consistency test for proposed input triples. -/
theorem moments_iff :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Moments ν a c) ↔ 0 < a ∧ a ≤ c := by
  constructor
  · rintro ⟨ν, hν, h⟩
    exact ⟨h.positive, h.ordered⟩
  · rintro ⟨ha,hac⟩
    obtain ⟨ν,hν,h,_⟩ := upper_attained ha hac
    exact ⟨ν,hν,h⟩

end Zitter.Hadronic
