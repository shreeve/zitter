/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExtremum

/-!
# The extremal charge with a support bound
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Of total charge z, place w on the outer shell and the rest at the origin.
Only used for 0 <= w <= z. -/
def endpoints (z w : ℝ) (H : ℝ≥0) : Measure ℝ≥0 :=
  singleShell (z - w) 0 + singleShell w H

instance endpoints_finite (z w : ℝ) (H : ℝ≥0) : IsFiniteMeasure (endpoints z w H) := by
  unfold endpoints
  infer_instance

variable {z w r : ℝ} {H R : ℝ≥0}

theorem endpoints_total (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) :
    (endpoints z w H).real univ = z := by
  rw [endpoints, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, single_total (sub_nonneg.mpr q),
    single_total p, sub_add_cancel]

theorem endpoints_int (z w : ℝ) (H : ℝ≥0) (F : ℝ≥0 → ℝ) :
    Integrable F (endpoints z w H) :=
  (single_int _ _ _).add_measure (single_int _ _ _)

theorem endpoints_eval (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) (F : ℝ≥0 → ℝ) :
    (∫ R, F R ∂endpoints z w H) = (z - w) * F 0 + w * F H := by
  rw [endpoints, integral_add_measure (single_int _ _ _) (single_int _ _ _),
    single_eval (sub_nonneg.mpr q), single_eval p]

theorem endpoints_square (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) :
    (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂endpoints z w H) = w * (H : ℝ) ^ 2 := by
  rw [endpoints_eval p q]
  simp

theorem endpoints_volume (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) (hr : 0 < r) :
    volumeExcess (endpoints z w H) r = w * shellArea r H / 6 := by
  rw [volumeExcess, endpoints_eval p q, area_outside (by simpa using hr.le)]
  simp

theorem endpoints_eq_of_ae (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (u : 0 < (H : ℝ))
    (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (e : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = w * (H : ℝ) ^ 2)
    (h : ∀ᵐ R ∂μ, R = 0 ∨ R = H) : μ = endpoints (μ.real univ) w H := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let k := (F H - F 0) / (H : ℝ) ^ 2
  have t : (fun R => F R) =ᵐ[μ] fun R => F 0 + k * (R : ℝ) ^ 2 := by
    filter_upwards [h] with R hr
    rcases hr with rfl|rfl
    · simp
    · unfold k
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 u.ne')]
      ring
  rw [endpoints_eval p q, integral_congr_ae t, integral_add (integrable_const _) (i.const_mul k),
    integral_const, smul_eq_mul, integral_const_mul, e]
  unfold k
  field_simp
  ring

/-- The chord joining the origin and the outer endpoint lies below the area. -/
theorem area_chord (hr : 0 < r) (h : (R : ℝ) ≤ (H : ℝ)) :
    shellArea r H * (R : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 * shellArea r R := by
  obtain ⟨d, _, l⟩ := area_tangent hr R
  have t := l 0
  rw [area_outside (by simpa using hr.le), NNReal.coe_zero] at t
  have u := sub_nonneg.mpr (pow_le_pow_left₀ (NNReal.coe_nonneg R) h 2)
  linarith only [mul_le_mul_of_nonneg_left t u,
    mul_le_mul_of_nonneg_left (l H) (sq_nonneg (R : ℝ))]

theorem area_chord_strict (p : 0 < (R : ℝ)) (h : (R : ℝ) < (H : ℝ)) :
    shellArea ((H : ℝ) / 2) H * (R : ℝ) ^ 2 <
      (H : ℝ) ^ 2 * shellArea ((H : ℝ) / 2) R := by
  have u := p.trans h
  have t := half_pos u
  have e : shellArea ((H : ℝ) / 2) H = (H : ℝ) ^ 2 / 2 := by
    rw [area_inside t (half_le_self u.le)]
    field_simp
    ring
  rw [e]
  rcases le_total (R : ℝ) ((H : ℝ) / 2) with a|a
  · rw [area_outside a]
    linarith only [mul_pos (sq_pos_of_pos p) (sq_pos_of_pos u)]
  rw [area_inside t a]
  have j : 0 < 2 * (R : ℝ) ^ 2 + 2 * H * R - (H : ℝ) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left a u.le, sq_pos_of_pos p]
  field_simp
  linarith only [mul_pos (sub_pos.mpr h) j]

end Zitter.BoundElectron
