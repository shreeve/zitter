/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceSobolev

/-!
# Removing the spinor amplitude regulator

A denotes the nonnegative amplitude, with L² norm one relative to
the normalized volume. The estimates remain valid at its zeros.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {A K E : X → ℝ} {q d R ℓ : ℝ}

theorem test_errors {a r t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hr : r = √(a ^ 2 + t ^ 2)) :
    0 < r ∧ r ≤ a + t ∧ a - t ≤ a ^ 2 / r := by
  have h : r ^ 2 = a ^ 2 + t ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]
  have hp : 0 < r := by rw [hr]; positivity
  have hu : r ≤ a + t := by nlinarith
  refine ⟨hp, hu, (le_div_iff₀ hp).2 ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hu ha, show a ≤ r by nlinarith]

/-- Unit L² norm bounds the square of the L¹ norm on a probability space. -/
theorem amplitude_mean (ha : Integrable A ν) (ia : Integrable (fun x => A x ^ 2) ν)
    (hn : (∫ x, A x ^ 2 ∂ν) = 1) : (∫ x, A x ∂ν) ^ 2 ≤ 1 := by
  have h := SelfField.integral_sq_of_pointwise ia (integrable_const (μ := ν) (1 : ℝ))
    ha (fun x => sq_nonneg _) (fun _ => zero_le_one) (fun _ => by simp)
  simpa [hn] using h

/-- If the regularized test holds at every positive regulator,
the limiting bound retains the full variance term. -/
theorem spin_regulator {B : ℝ} (ia : Integrable A ν) (ha : ∀ x, 0 ≤ A x)
    (hb : 0 ≤ B) (hl : 0 ≤ ℓ)
    (ht : ∀ t : ℝ, 0 < t → ∀ r : X → ℝ, (∀ x, r x = √(A x ^ 2 + t ^ 2)) →
      Integrable r ν ∧ Integrable (fun x => A x ^ 2 / r x) ν ∧
        q ^ 2 * (∫ x, A x ^ 2 / r x ∂ν) ^ 2 ≤ B *
          (d ^ 2 - R / 8 - 3 / 8 * ℓ * (1 - (∫ x, r x ∂ν) ^ 2))) :
    q ^ 2 * (∫ x, A x ∂ν) ^ 2 ≤ B *
      (d ^ 2 - R / 8 - 3 / 8 * ℓ * (1 - (∫ x, A x ∂ν) ^ 2)) := by
  let b := ∫ x, A x ∂ν
  have h0 : 0 ≤ b := integral_nonneg ha
  let f (t : ℝ) := q ^ 2 * (b ^ 2 - 2 * b * t)
  let g (t : ℝ) := B * (d ^ 2 - R / 8 - 3 / 8 * ℓ * (1 - (b + t) ^ 2))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  suffices f 0 ≤ g 0 by simpa [f, g, b] using this
  refine le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Ioi 0))
    (hg.continuousWithinAt (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
  let r (x : X) := √(A x ^ 2 + t ^ 2)
  obtain ⟨ir, iu, hu⟩ := ht t hp r (fun _ => rfl)
  have he (x : X) := test_errors (r := r x) (ha x) hp rfl
  have ht' := integrable_const (μ := ν) t
  have hu' : b - t ≤ ∫ x, A x ^ 2 / r x ∂ν := by
    have h := integral_mono (ia.sub ht') iu (fun x => (he x).2.2)
    erw [integral_sub ia ht'] at h
    simpa [b] using h
  have hr : (∫ x, r x ∂ν) ^ 2 ≤ (b + t) ^ 2 := by
    refine pow_le_pow_left₀ (integral_nonneg (fun x => (he x).1.le)) ?_ 2
    have h := integral_mono ir (ia.add ht') (fun x => (he x).2.1)
    erw [integral_add ia ht'] at h
    simpa [b] using h
  refine le_trans ?_ (hu.trans ?_)
  · exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_left hu' h0,
        sq_nonneg ((∫ x, A x ^ 2 / r x ∂ν) - b)]) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) (by positivity)) _) hb

end Zitter.MassScale
