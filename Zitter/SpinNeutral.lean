/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinChargePoint
import Zitter.SpinRegularity

/-!
# A light invariant scalar mode

Integrate the refined eigenspinor gradient inequality, with the
Lichnerowicz and neutral scalar Poincare identities as inputs.
The dimension n is written as a real to simplify the coefficients.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {A K E : X → ℝ} {q d R ℓ : ℝ}

/-- The Dirac eigenvalue also bounds the invariant scalar spectral gap
times the variance. The constant uses the internal dimension n. -/
theorem neutral_gap {n : ℝ} (ia : Integrable A ν)
    (ia' : Integrable (fun x => A x ^ 2) ν) (ie : Integrable E ν)
    (ha : ∀ x, 0 ≤ A x) (hn : (∫ x, A x ^ 2 ∂ν) = 1)
    (hd : (∫ x, E x ∂ν) = d ^ 2 - R / 4) (hl : 0 ≤ ℓ)
    (ht : ∀ t : ℝ, 0 < t → ∀ r : X → ℝ, (∀ x, r x = √(A x ^ 2 + t ^ 2)) →
      Integrable r ν ∧ ∃ H : X → ℝ, Integrable H ν ∧
        (∀ x, n ^ 2 * H x + (n - 1) * d ^ 2 * A x ^ 2 ≤ n * (n - 1) * E x) ∧
        ℓ * ((∫ x, r x ^ 2 ∂ν) - (∫ x, r x ∂ν) ^ 2) ≤ (∫ x, H x ∂ν)) :
    n ^ 2 * ℓ * (1 - (∫ x, A x ∂ν) ^ 2) ≤ (n - 1) ^ 2 * d ^ 2 - n * (n - 1) * R / 4 := by
  let b := ∫ x, A x ∂ν
  let f (t : ℝ) := n ^ 2 * ℓ * (1 - (b + t) ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  suffices f 0 ≤ (n - 1) ^ 2 * d ^ 2 - n * (n - 1) * R / 4 by simpa [f, b] using this
  refine le_of_tendsto (hf.continuousWithinAt (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
  let r (x : X) := √(A x ^ 2 + t ^ 2)
  obtain ⟨ir, H, ih, he, hℓ⟩ := ht t hp r (fun _ => rfl)
  have hr' : (∫ x, r x ^ 2 ∂ν) = 1 + t ^ 2 := by
    have es (x : X) : r x ^ 2 = A x ^ 2 + t ^ 2 := by unfold r; rw [Real.sq_sqrt (by positivity)]
    simp only [es]
    rw [integral_add ia' (integrable_const (μ := ν) (t ^ 2)), hn]
    simp
  have hr : (∫ x, r x ∂ν) ^ 2 ≤ (b + t) ^ 2 := by
    have e (x : X) := test_errors (r := r x) (ha x) hp rfl
    refine pow_le_pow_left₀ (integral_nonneg (fun x => (e x).1.le)) ?_ 2
    have ht' := integrable_const (μ := ν) t
    have h := integral_mono ir (ia.add ht') (fun x => (e x).2.1)
    erw [integral_add ia ht'] at h
    simpa [b] using h
  have h := integral_mono ((ih.const_mul (n ^ 2)).add (ia'.const_mul ((n - 1) * d ^ 2)))
    (ie.const_mul (n * (n - 1))) he
  erw [integral_add (ih.const_mul (n ^ 2)) (ia'.const_mul ((n - 1) * d ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, hd, hn] at h
  rw [hr'] at hℓ
  have h1 : ℓ * (1 - (b + t) ^ 2) ≤ ∫ x, H x ∂ν :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hl) hℓ
  unfold f
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg n), h]

end Zitter.MassScale
