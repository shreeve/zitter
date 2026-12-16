/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinConcentration

/-!
# From a small overlap to a long direction

D is the diameter of the orbit space. On a closed product with
nonnegative internal Ricci curvature use scalar heat domination
and the Li-Yau Harnack estimate. Only these two analytic inputs
and preservation of the mean are assumed in the optimization.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
variable {A K E : X → ℝ} {q d R ℓ : ℝ}

/-- Integrate pointwise heat comparison on normalized volume. -/
theorem heat_overlap {h u : X → ℝ} {C T : ℝ} (ia : Integrable A ν)
    (ia' : Integrable (fun x => A x ^ 2) ν) (iu : Integrable u ν)
    (ha : ∀ x, 0 ≤ A x) (hn : (∫ x, A x ^ 2 ∂ν) = 1)
    (ht : 0 ≤ T) (hc : ∀ x, A x ≤ T * h x)
    (hy : ∀ x y, h x ≤ C * u y) (hu : (∫ x, u x ∂ν) = (∫ x, A x ∂ν)) :
    1 ≤ (∫ x, A x ∂ν) ^ 2 * (T * C) := by
  let b := ∫ x, A x ∂ν
  have he (x : X) : A x ≤ T * C * b := by
    have hh := integral_mono (integrable_const (μ := ν) (h x)) (iu.const_mul C) (hy x)
    rw [integral_const_mul, hu] at hh
    have h1 : h x ≤ C * b := by simpa [b] using hh
    rw [mul_assoc]
    exact (hc x).trans (mul_le_mul_of_nonneg_left h1 ht)
  have h1 := integral_mono ia' (ia.const_mul (T * C * b))
    (fun x => by
      change A x ^ 2 ≤ T * C * b * A x
      rw [sq]
      exact mul_le_mul_of_nonneg_right (he x) (ha x))
  rw [hn, integral_const_mul] at h1
  dsimp [b] at h1
  linarith only [h1]

/-- Use heat times t and t+v chosen in terms of mass and diameter.
The two inputs on h and u hold for the scalar heat evolution of A
on a compact space with nonnegative Ricci curvature and d² ≤ m². -/
theorem spin_diameter {m D n : ℝ} (hm : 0 < m) (hd : 0 < D) (hn : 0 < n)
    (ia : Integrable A ν) (ia' : Integrable (fun x => A x ^ 2) ν)
    (ha : ∀ x, 0 ≤ A x) (hu : (∫ x, A x ^ 2 ∂ν) = 1)
    (ht : ∀ t v : ℝ, 0 < t → 0 < v → ∃ h u : X → ℝ, Integrable u ν ∧
      (∀ x, A x ≤ exp (m ^ 2 * t) * h x) ∧
      (∀ x y, h x ≤ (exp (D ^ 2 / (4 * v)) * ((t + v) / t) ^ (n / 2)) * u y) ∧
      (∫ x, u x ∂ν) = (∫ x, A x ∂ν)) :
    1 ≤ (∫ x, A x ∂ν) ^ 2 * (exp n * (1 + (m * D / n) ^ 2) ^ (n / 2)) := by
  let t := n / (2 * m ^ 2)
  let v := D ^ 2 / (2 * n)
  obtain ⟨h, u, iu, h1, h2, h3⟩ := ht t v (by unfold t; positivity) (by unfold v; positivity)
  have hv := heat_overlap ia ia' iu ha hu (exp_pos _).le h1 h2 h3
  rw [← mul_assoc (exp _), ← exp_add,
    show m ^ 2 * t + D ^ 2 / (4 * v) = n by unfold t v; field_simp; ring,
    show (t + v) / t = 1 + (m * D / n) ^ 2 by unfold t v; field_simp] at hv
  exact hv

/-- Six internal dimensions as a benchmark, without assuming a
particular topology. Diameter times mass must exceed 22 million. -/
theorem six_diameter {b m D : ℝ} (hm : 0 < m) (hd : 0 < D) (hb : b ^ 2 < 1 / 10 ^ 42)
    (h : 1 ≤ b ^ 2 * (exp 6 * (1 + (m * D / 6) ^ 2) ^ ((6 : ℝ) / 2))) :
    22000000 < m * D := by
  rw [show (6 : ℝ) / 2 = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul] at h
  norm_num only [Nat.cast_ofNat, mul_one] at h
  by_contra! hD
  have hh : 1 + (m * D / 6) ^ 2 ≤ 1 + ((22000000 : ℝ) / 6) ^ 2 := by
    gcongr
  have he : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
  have hE := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) he 6)
    (pow_le_pow_left₀ (by positivity) hh 3) (by positivity) (by positivity)) (sq_nonneg b)
  have hB := mul_le_mul_of_nonneg_right hb.le
    (show 0 ≤ (2.72 : ℝ) ^ 6 * (1 + ((22000000 : ℝ) / 6) ^ 2) ^ 3 by positivity)
  exact (by norm_num : (1 : ℝ) / 10 ^ 42 * (2.72 ^ 6 * (1 + (22000000 / 6) ^ 2) ^ 3) < 1).not_ge
    (h.trans (hE.trans hB))

end Zitter.MassScale
