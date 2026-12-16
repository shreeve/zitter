/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinRegularity

/-!
# What it costs to concentrate an internal spinor

The volume is normalized. The unweighted average amplitude b is small
when the charge is large relative to the mass. There is then a small
set carrying most of the wave probability.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {A K E : X → ℝ} {q d R ℓ : ℝ}

/-- A measurable amplitude threshold exhibits concentration
without a density estimate or a pointwise positivity assumption. -/
theorem amplitude_concentration (ia : Integrable A ν) (ma : Measurable A)
    (ia' : Integrable (fun x => A x ^ 2) ν) (ha : ∀ x, 0 ≤ A x)
    (hn : (∫ x, A x ^ 2 ∂ν) = 1) {c : ℝ} (hc : 0 < c) :
    ∃ S : Set X, MeasurableSet S ∧ ν.real S * c ≤ (∫ x, A x ∂ν) ∧
      1 - c * (∫ x, A x ∂ν) ≤ ∫ x in S, A x ^ 2 ∂ν := by
  let S := {x | c ≤ A x}
  have hs : MeasurableSet S := measurableSet_le measurable_const ma
  have hu (T : Set X) := setIntegral_le_integral (s := T) ia (Eventually.of_forall ha)
  refine ⟨S, hs, ?_, ?_⟩
  · have he := setIntegral_mono_on (integrable_const (μ := ν) c).integrableOn
      ia.integrableOn hs (fun _ hx => hx)
    rw [setIntegral_const, smul_eq_mul] at he
    exact he.trans (hu S)
  · have he := setIntegral_mono_on ia'.integrableOn (ia.const_mul c).integrableOn
      hs.compl (fun x hx => by
        change A x ^ 2 ≤ c * A x
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (ha x))
    rw [integral_const_mul] at he
    linarith only [he, hn, integral_add_compl hs ia', mul_le_mul_of_nonneg_left (hu Sᶜ) hc.le]

/-- If the mean amplitude squared is below 10⁻⁴², over 90 percent
of the probability lives on under 10⁻⁴¹ of the normalized volume. -/
theorem electron_concentration (ia : Integrable A ν) (ma : Measurable A)
    (ia' : Integrable (fun x => A x ^ 2) ν) (ha : ∀ x, 0 ≤ A x)
    (hn : (∫ x, A x ^ 2 ∂ν) = 1)
    (hs : (∫ x, A x ∂ν) ^ 2 < 1 / 10 ^ 42) :
    ∃ S : Set X, MeasurableSet S ∧ ν.real S < 1 / 10 ^ 41 ∧
      9 / 10 < ∫ x in S, A x ^ 2 ∂ν := by
  have he : (∫ x, A x ∂ν) < 1 / 10 ^ 21 := by nlinarith
  obtain ⟨S, hm, hu, hv⟩ := amplitude_concentration ia ma ia' ha hn
    (show 0 < (10 : ℝ) ^ 20 by norm_num)
  exact ⟨S, hm, by linarith, by linarith⟩

end Zitter.MassScale
