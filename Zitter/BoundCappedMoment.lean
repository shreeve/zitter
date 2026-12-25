/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCapped

/-!
# Turning a shape constraint into a radius bound without a radius input
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

variable {R A v : ℝ}

theorem capped_square (p : 0 < H) (x : ℝ) :
    x ^ 2 - 4 / (27 * H ^ 4) * x ^ 6 ≤ min H x ^ 2 := by
  rcases le_total x H with h|h
  · rw [min_eq_right h]
    exact sub_le_self _ (by positivity)
  rw [min_eq_left h]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (2 * x ^ 2 - 3 * H ^ 2))
    (show 0 ≤ x ^ 2 + 3 * H ^ 2 by positivity)]

theorem capped_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (p : 0 < H) :
    Integrable (fun R : ℝ≥0 => min H (R : ℝ) ^ 2) μ := by
  apply (integrable_const (H ^ 2)).mono' (by fun_prop)
  filter_upwards with R
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_min p.le (NNReal.coe_nonneg R)) (min_le_left _ _) _

/-- Only the dimensionless shape information v ≤ R₂/R₆ and a putative
lower bound A on the rms radius R enter the right hand side. -/
theorem capped_moment (p : 0 < H) (q : 0 < A) (h : A ≤ R) (hv : 0 < v)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / v) ^ 6) :
    μ.real univ * (A ^ 2 - 4 / (27 * H ^ 4) * (A / v) ^ 6) ≤
      ∫ x : ℝ≥0, min H (x : ℝ) ^ 2 ∂μ := by
  let k := A / R
  let t := 4 / (27 * H ^ 4) * k ^ 6
  have hr := q.trans_le h
  have hk : 0 < k := div_pos q hr
  have l : k ≤ 1 := (div_le_one hr).mpr h
  have y : Integrable (fun x : ℝ≥0 => k ^ 2 * (x : ℝ) ^ 2 - t * (x : ℝ) ^ 6) μ :=
    (i.const_mul _).sub (j.const_mul _)
  refine le_trans ?_ (integral_mono y (capped_int μ p) ?_)
  · rw [integral_sub (i.const_mul _) (j.const_mul _), integral_const_mul,
      integral_const_mul, u]
    apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left w
      (show 0 ≤ t by unfold t; positivity)) _)
    unfold t k
    apply le_of_eq
    field_simp
  intro x
  dsimp only
  refine le_trans ?_ (pow_le_pow_left₀
    (le_min p.le (mul_nonneg hk.le (NNReal.coe_nonneg x)))
    (min_le_min le_rfl (mul_le_of_le_one_left (NNReal.coe_nonneg x) l)) 2)
  simpa only [t, mul_pow, mul_assoc] using capped_square p (k * x)

end Zitter.BoundElectron
