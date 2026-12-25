/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGapProduct

/-!
# Bounding a physical fine-structure interval with rational endpoints
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M d L U F H : ℝ}

theorem pointGap_box (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (b : u ^ 2 = k ^ 2 + 1 + 2 * g)
    (j : ((k + g) * (k + 1) ^ 2 * u ^ 2) *
      (root (z / (k + 1)) + (g + 1) / u) ∈ Icc L U)
    (v : 0 < L) (t : 0 ≤ F) (w : 0 ≤ H)
    (x : F * U < M * (2 * z ^ 4)) (y : M * (2 * z ^ 4) < H * L) :
    M * pointGap z k ∈ Ioo F H := by
  let D := ((k + g) * (k + 1) ^ 2 * u ^ 2) * (root (z / (k + 1)) + (g + 1) / u)
  have p : 0 < D := v.trans_le j.1
  have i : M * pointGap z k * D = M * (2 * z ^ 4) := by
    rw [mul_assoc, show pointGap z k * D = _ from pointGap_product hk hz hu hg hp a b]
  constructor
  · apply lt_of_mul_lt_mul_right _ p.le
    exact ((mul_le_mul_of_nonneg_left j.2 t).trans_lt x).trans_eq i.symm
  apply lt_of_mul_lt_mul_right _ p.le
  exact i.trans_lt (y.trans_le (mul_le_mul_of_nonneg_left j.1 w))

theorem gap_product_box (k : ℝ) (hk : 1 ≤ k)
    {g₁ g₂ u₁ u₂ f₁ f₂ : ℝ}
    (a : g ∈ Icc g₁ g₂) (b : u ^ 2 ∈ Icc u₁ u₂)
    (c : t ∈ Icc f₁ f₂)
    (p : 0 < g₁) (q : 0 < u₁) (s : 0 < f₁) :
    ((k + g) * (k + 1) ^ 2 * u ^ 2) * t ∈
      Icc (((k + g₁) * (k + 1) ^ 2 * u₁) * f₁) (((k + g₂) * (k + 1) ^ 2 * u₂) * f₂) := by
  have kp := zero_lt_one.trans_le hk
  have i := p.trans_le a.1
  have j := i.trans_le a.2
  exact ⟨mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_right (add_le_add_right a.1 _) (sq_nonneg _)) b.1 q.le
      (by positivity)) c.1 s.le (by positivity),
    mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_right (add_le_add_right a.2 _) (sq_nonneg _)) b.2 (sq_nonneg _)
      (by positivity)) c.2 (s.le.trans c.1) (by have := q.trans_le (b.1.trans b.2); positivity)⟩

end Zitter.BoundElectron
