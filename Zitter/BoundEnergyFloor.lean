/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLower

/-!
# A lower bound using the second and third electric moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z r E C A : ℝ} {V P Q : ℝ → ℝ} {n : ℕ}

theorem natural_missing (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hn : 0 < n)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ n) μ) :
    let F := fun r : ℝ => missing (μ.real univ) (shells μ) r * r ^ (n - 1)
    IntegrableOn F (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), F r) = (∫ R : ℝ≥0, (R : ℝ) ^ n ∂μ) / (n * ((n : ℝ) + 1)) := by
  have j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ (n : ℝ)) μ := by
    simpa only [Real.rpow_natCast] using i
  have b := missing_moment μ (by positivity) j
  have e : rawMoment (μ.real univ) (shells μ) n = fun r =>
      missing (μ.real univ) (shells μ) r * r ^ (n - 1) := by
    funext r
    rw [rawMoment, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn, Real.rpow_natCast]
  rw [e, electricMoment] at b
  simpa only [Real.rpow_natCast] using b

theorem Radial.radius_energy (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h : Radial m E (shells μ) P Q) (d : Regular P Q) (l : Localized P Q)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hE : 0 < E)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (lower : ∀ r, 0 < r → C * (r ^ 2 * (1 - A * r)) ≤ density P Q r) :
    C * ((∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) / 6 - A * ((∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) / 12)) ≤
      (E - m * root (μ.real univ)) * weight P Q := by
  have a := natural_missing μ (by decide) i
  have b := natural_missing μ (by decide) j
  norm_num at a b
  let W := missing (μ.real univ) (shells μ)
  have k := b.1.integrable.const_mul A
  have u : IntegrableOn (fun r => W r * r - A * (W r * r ^ 2)) (Ioi 0) := a.1.integrable.sub k
  have t := h.state_lower d l hz hu hE (spherical_source μ).1 (u.integrable.const_mul C)
    (fun r hr => by
      have w := mul_le_mul_of_nonneg_left (lower r hr)
        (sub_nonneg.mpr (shells_above_point μ r hr).1)
      refine le_trans (le_of_eq ?_) w
      unfold W missing effective point
      field_simp
      ring)
  unfold W at t
  rw [integral_const_mul, integral_sub a.1 k, integral_const_mul, a.2, b.2] at t
  exact t

end Zitter.BoundElectron
