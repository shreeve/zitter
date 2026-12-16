/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinChargeIntegral
import Zitter.SpinRegularity

/-!
# A mass or a small neutral spectral gap

The geometric inputs are the spinorial Lie derivative tested against
iψ/√(|ψ|²+t²), the pointwise estimates, the integrated Lichnerowicz
formula and scalar Poincare on invariant functions. In this file A is
the amplitude and K is the squared length of the action generator.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {A K E : X → ℝ} {q d R ℓ : ℝ}

/-- Under the displayed geometric hypotheses, an internal Dirac
eigenvalue pays for the mean amplitude through charge and for the
remaining variance through the scalar spectral gap. -/
theorem spin_gap (ik : Integrable K ν) (ia : Integrable A ν)
    (ia' : Integrable (fun x => A x ^ 2) ν) (ie : Integrable E ν)
    (hk : ∀ x, 0 ≤ K x) (ha : ∀ x, 0 ≤ A x)
    (hn : (∫ x, A x ^ 2 ∂ν) = 1) (hd : (∫ x, E x ∂ν) = d ^ 2 - R / 4)
    (hl : 0 ≤ ℓ)
    (ht : ∀ t : ℝ, 0 < t → ∀ r : X → ℝ, (∀ x, r x = √(A x ^ 2 + t ^ 2)) →
      Integrable r ν ∧ Integrable (fun x => A x ^ 2 / r x) ν ∧
      ∃ H J U : X → ℝ, Integrable H ν ∧ Integrable (fun x => 2 * J x - U x) ν ∧
        (∀ x, H x ∈ Icc 0 (E x)) ∧ (∀ x, J x ^ 2 ≤ K x * (E x - H x)) ∧
        (∀ x, U x ^ 2 ≤ K x * (4 * d ^ 2 * A x ^ 2 + H x)) ∧
        (∫ x, 2 * J x - U x ∂ν) = 4 * q * (∫ x, A x ^ 2 / r x ∂ν) ∧
        ℓ * ((∫ x, r x ^ 2 ∂ν) - (∫ x, r x ∂ν) ^ 2) ≤ (∫ x, H x ∂ν)) :
    q ^ 2 * (∫ x, A x ∂ν) ^ 2 ≤ (∫ x, K x ∂ν) *
      (d ^ 2 - R / 8 - 3 / 8 * ℓ * (1 - (∫ x, A x ∂ν) ^ 2)) := by
  have hK := integral_nonneg (μ := ν) hk
  refine spin_regulator ia ha hK hl ?_
  intro t hp r hr
  obtain ⟨ir, iu, H, J, U, ih, ij, hh, hj, hv, ht', hℓ⟩ := ht t hp r hr
  refine ⟨ir, iu, ?_⟩
  have h := spin_charge_integral ik ia' ie ih ij hk (fun _ => sq_nonneg _)
    hh hj hv ht' hn hd
  have hr' : (∫ x, r x ^ 2 ∂ν) = 1 + t ^ 2 := by
    have he (x : X) : r x ^ 2 = A x ^ 2 + t ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]
    simp only [he]
    rw [integral_add ia' (integrable_const (μ := ν) (t ^ 2)), hn]
    simp
  rw [hr'] at hℓ
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hl (sq_nonneg t)]) hK)

/-- The unregularized spin identity instead tests against iψ.
It gives a complementary bound using any pointwise upper bound C
on the squared length of the Killing field. -/
theorem spin_orbit {J U : X → ℝ} {C : ℝ}
    (ik : Integrable (fun x => K x * A x ^ 2) ν)
    (ia : Integrable (fun x => A x ^ 2) ν) (ie : Integrable E ν)
    (iu : Integrable (fun x => 2 * J x - U x) ν)
    (hk : ∀ x, K x ∈ Icc 0 C) (he : ∀ x, 0 ≤ E x)
    (hj : ∀ x, J x ^ 2 ≤ K x * A x ^ 2 * E x)
    (hv : ∀ x, U x ^ 2 ≤ K x * A x ^ 2 * (4 * d ^ 2 * A x ^ 2))
    (ht : (∫ x, 2 * J x - U x ∂ν) = 4 * q)
    (hn : (∫ x, A x ^ 2 ∂ν) = 1) (hd : (∫ x, E x ∂ν) = d ^ 2 - R / 4) :
    q ^ 2 ≤ C * (d ^ 2 - R / 8) := by
  have h := spin_charge_integral (b := 1) ik ia ie (integrable_const (μ := ν) (0 : ℝ))
    iu (fun x => mul_nonneg (hk x).1 (sq_nonneg _)) (fun _ => sq_nonneg _)
    (fun x => ⟨le_rfl, he x⟩) (by simpa using hj) (by simpa using hv) (by simpa using ht) hn hd
  have hu : (∫ x, K x * A x ^ 2 ∂ν) ≤ C := by
    have hp := integral_mono ik (ia.const_mul C)
      (fun x => mul_le_mul_of_nonneg_right (hk x).2 (sq_nonneg _))
    rwa [integral_const_mul, hn, mul_one] at hp
  have hr : 0 ≤ d ^ 2 - R / 8 := by linarith [integral_nonneg (μ := ν) he, sq_nonneg d]
  exact le_trans (by simpa using h) (mul_le_mul_of_nonneg_right hu hr)

end Zitter.MassScale
