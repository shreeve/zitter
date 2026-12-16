/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronBounds

/-!
# From a dispersive spectral integral to the probability problem

Let ν be a positive spectral measure, conventionally ρ(t) dt/t,
and x = t₀/t. No total-mass bound on ν is needed. We prove the change
of measure x dν / M₀, the scaling to y = b*x and the normalization
of the magnetic contribution from the vector kernel. Here b = m²/t₀.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : X → ℝ}
variable {b M₀ M₁ M₂ : ℝ}

private theorem normalize (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (h0 : 0 < M₀) (e0 : (∫ t, x t ∂ν) = M₀) (hb : 0 < b) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, 0 < y) ∧
      ∀ f : ℝ → ℝ, StronglyMeasurable f →
        (∫ y, f y ∂μ) = ∫ t, x t / M₀ * f (b*x t) ∂ν := by
  let w (t : X) := ENNReal.ofReal (x t / M₀)
  let g (t : X) := b*x t
  have mw : Measurable w := by unfold w; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have ix : Integrable x ν := by
    by_contra h
    exact h0.ne' (e0.symm.trans (integral_undef h))
  refine ⟨(ν.withDensity w).map g, ⟨?_⟩, ?_, ?_⟩
  · have n : 0 ≤ᵐ[ν] fun t => x t / M₀ := pos.mono fun _ h => (div_pos h h0).le
    rw [Measure.map_apply mg MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal (ix.div_const _) n,
      integral_div, e0, div_self h0.ne', ENNReal.ofReal_one]
  · rw [ae_map_iff mg.aemeasurable (by exact measurableSet_Ioi)]
    filter_upwards [(withDensity_absolutelyContinuous ν w).ae_le pos] with t ht
    exact mul_pos hb ht
  · intro f hf
    have lt : ∀ᵐ t ∂ν, w t < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [integral_map mg.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul mw lt]
    refine integral_congr_ae ?_
    filter_upwards [pos] with t ht
    simp [w, g, ENNReal.toReal_ofReal (div_pos ht h0).le]

/-- The conventional leading-order dispersive HVP input. The electromagnetic
factor in ρ is included in ν, while α here comes from the outer vertex. -/
def dispersive (ν : Measure X) (x : X → ℝ) (α b : ℝ) :=
  α/(2*π) * ∫ t, VectorMoment.moment (1/(b*x t)) ∂ν

/-- No model for the spectrum. Positivity of the three input integrals
excludes Lean's default value zero for a nonintegrable function. -/
theorem spectrum_reduction (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (h0 : 0 < M₀) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (e0 : (∫ t, x t ∂ν) = M₀) (e1 : (∫ t, x t ^ 2 ∂ν) = M₁)
    (e2 : (∫ t, x t ^ 3 ∂ν) = M₂) (hb : 0 < b) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Moments μ (b*M₁/M₀) (b*M₂/M₁) ∧
      (∀ᵐ y ∂μ, 0 < y) ∧ Integrable (fun t => VectorMoment.moment (1/(b*x t))) ν ∧
      ∀ α, dispersive ν x α b = α*b*M₀/(3*π) * ∫ y, weight y ∂μ := by
  obtain ⟨μ,hμ,hp,he⟩ := normalize meas pos h0 e0 hb
  have first : (∫ y, y ∂μ) = b*M₁/M₀ := by
    rw [he _ (by fun_prop)]
    have u (t : X) : x t / M₀ * (b*x t) = b/M₀ * x t ^ 2 := by ring
    simp_rw [u]
    rw [integral_const_mul, e1]
    ring
  have second : (∫ y, y^2 ∂μ) = b*M₁/M₀ * (b*M₂/M₁) := by
    rw [he _ (by fun_prop)]
    have u (t : X) : x t / M₀ * (b*x t)^2 = b^2/M₀ * x t ^ 3 := by ring
    simp_rw [u]
    rw [integral_const_mul, e2]
    field_simp
  have sq : Integrable (fun y => y^2) μ := by
    by_contra h
    have e := second.symm.trans (integral_undef h)
    exact (show 0 < b*M₁/M₀ * (b*M₂/M₁) by positivity).ne' e
  have support : ∀ᵐ y ∂μ, 0 ≤ y := hp.mono (fun _ h => h.le)
  have eq : (fun t => VectorMoment.moment (1/(b*x t))) =ᵐ[ν]
      fun t => (2*b*M₀/3) * (x t/M₀ * weight (b*x t)) := by
    filter_upwards [pos] with t ht
    rw [weight_moment (mul_pos hb ht)]
    field_simp
  refine ⟨μ,hμ,⟨by positivity,support,sq,first,second⟩,hp,?_,?_⟩
  · have ix : Integrable x ν := by
      by_contra h
      exact h0.ne' (e0.symm.trans (integral_undef h))
    have m : Measurable (fun t => x t/M₀ * weight (b*x t)) :=
      (meas.div_const _).mul (weight_measurable.measurable.comp (meas.const_mul _))
    refine Integrable.congr (Integrable.const_mul ?_ _) eq.symm
    refine (ix.div_const M₀).mono' m.aestronglyMeasurable ?_
    filter_upwards [pos] with t ht
    obtain ⟨l,u⟩ := weight_range (mul_pos hb ht).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_pos ht h0).le l)]
    exact mul_le_of_le_one_right (div_pos ht h0).le u
  · intro α
    rw [dispersive, integral_congr_ae eq, integral_const_mul, he weight weight_measurable]
    ring

end Zitter.Hadronic
