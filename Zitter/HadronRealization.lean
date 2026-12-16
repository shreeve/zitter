/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronTest

/-!
# Returning to the unnormalized physical spectrum

Every normalized distribution on strictly positive inverse masses with
the given moments yields an original spectral measure with the same
three prescribed integrals. This checks that normalization has neither
lost a constraint nor enlarged the set of responses.
-/

noncomputable section
namespace Zitter.Hadronic
open Real MeasureTheory Set
open scoped ENNReal

variable {b M₀ M₁ M₂ : ℝ}

/-- Invert the change of measure using x = y/b. The new spectral measure
has density M₀/x against the normalized distribution. -/
theorem spectrum_realization {v : ℝ} (hb : 0 < b) (h0 : 0 < M₀) (h1 : 0 < M₁)
    (hv : v ∈ responses (b * M₁ / M₀) (b * M₂ / M₁)) :
    ∃ ν : Measure ℝ, (∀ᵐ y ∂ν, 0 < y/b) ∧
      (∫ y, y/b ∂ν) = M₀ ∧ (∫ y, (y/b)^2 ∂ν) = M₁ ∧ (∫ y, (y/b)^3 ∂ν) = M₂ ∧
      ∀ α, dispersive ν (fun y => y/b) α b = α*b*M₀/(3*π) * v := by
  obtain ⟨μ,hμ,h,hp,rfl⟩ := hv
  let w (y : ℝ) := ENNReal.ofReal (M₀/(y/b))
  have m : Measurable w := by unfold w; fun_prop
  have lt : ∀ᵐ y ∂μ, w y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e (f : ℝ → ℝ) : (∫ y, f y ∂μ.withDensity w) = ∫ y, M₀/(y/b)*f y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul m lt]
    refine integral_congr_ae ?_
    filter_upwards [hp] with y hy
    exact congrArg (fun a => a * f y) (ENNReal.toReal_ofReal (div_pos h0 (div_pos hy hb)).le)
  refine ⟨μ.withDensity w, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [(withDensity_absolutelyContinuous μ w).ae_le hp] with y hy
    exact div_pos hy hb
  · rw [e]
    have u : (∫ _ : ℝ, M₀ ∂μ) = M₀ := by simp
    refine Eq.trans (integral_congr_ae ?_) u
    filter_upwards [hp] with y hy
    field_simp
  · rw [e]
    have u : (∫ y, M₀/b*y ∂μ) = M₁ := by rw [integral_const_mul,h.first]; field_simp
    refine Eq.trans (integral_congr_ae ?_) u
    filter_upwards [hp] with y hy
    field_simp
  · rw [e]
    have u : (∫ y, M₀/b^2*y^2 ∂μ) = M₂ := by rw [integral_const_mul,h.second]; field_simp
    refine Eq.trans (integral_congr_ae ?_) u
    filter_upwards [hp] with y hy
    field_simp
  · intro α
    have f : (∫ y, M₀/(y/b)*VectorMoment.moment (1/(b*(y/b))) ∂μ) =
        2*b*M₀/3 * ∫ y, weight y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hp] with y hy
      rw [weight_moment hy, mul_div_cancel₀ _ hb.ne']
      field_simp
    rw [dispersive, e, f]
    ring

/-- All triples covered by the electron test have actual positive
spectral witnesses in the unnormalized formulation. -/
theorem box_realized (h0 : M₀ ∈ Icc (0.000715 : ℝ) 0.0007202)
    (h1 : M₁ ∈ Icc (0.00011581 : ℝ) 0.00011707)
    (h2 : M₂ ∈ Icc (0.00003012 : ℝ) 0.00003070) :
    ∃ (ν : Measure ℝ) (x : ℝ → ℝ), Measurable x ∧ (∀ᵐ t ∂ν, 0 < x t) ∧
      (∫ t, x t ∂ν) = M₀ ∧ (∫ t, x t ^ 2 ∂ν) = M₁ ∧ (∫ t, x t ^ 3 ∂ν) = M₂ := by
  obtain ⟨v,hv⟩ := input_feasible h0 h1 h2
  obtain ⟨ν,p,e,f,g,_⟩ := spectrum_realization electronB_pos (by linarith [h0.1] : 0 < M₀)
    (by linarith [h1.1] : 0 < M₁) hv
  exact ⟨ν,fun y => y/electronB, by fun_prop, p,e,f,g⟩

end Zitter.Hadronic
