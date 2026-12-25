/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiScale

/-!
# The filled sphere as the sharp-surface limit
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

/-- Fermi shapes of fixed a+c = 1, including both endpoints. -/
def fermiShape (z t : ℝ) : Measure ℝ≥0 :=
  if t = 0 then filled z 1 else fermiSource z t (1 - t)

instance shape_finite (z t : ℝ) : IsFiniteMeasure (fermiShape z t) := by
  unfold fermiShape
  split <;> infer_instance

theorem shape_total (hz : 0 < z) (ht : 0 ≤ t) :
    (fermiShape z t).real univ = z := by
  rcases ht.eq_or_lt with h|h
  · rw [fermiShape, ← h, ite_eq_left rfl, filled_total hz.le one_pos]
  rw [fermiShape, ite_eq_right h.ne', fermi_total hz h]

theorem shape_no_core (hz : 0 < z) (ht : 0 ≤ t) : fermiShape z t {0} = 0 := by
  rcases ht.eq_or_lt with h|h
  · rw [fermiShape, ← h, ite_eq_left rfl, ← measureReal_eq_zero_iff,
      show ({0} : Set ℝ≥0) = Iic 0 by ext; simp, filled_enclosed hz.le one_pos]
    norm_num
  rw [fermiShape, ite_eq_right h.ne', fermi_no_core hz h]

def shapeRadial (t : ℝ) : ℝ → ℝ :=
  if t = 0 then (Iic 1).indicator (fun x => x ^ 2) else fermiRadial 1 t (1 - t)

theorem shape_measurable (t : ℝ) : Measurable (shapeRadial t) := by
  unfold shapeRadial
  split
  · exact Measurable.indicator (by fun_prop) measurableSet_Iic
  exact (fermi_cont one_pos _ _).measurable

theorem shape_field (hz : 0 < z) (ht : 0 ≤ t) (hs : 0 < s) (hr : 0 < r) :
    shells (dilate (fermiShape z t) s) r =
    - (∫ x in Ioi (0 : ℝ), shapeRadial t x / max r (s * x)) /
      ((∫ x in Ioi (0 : ℝ), shapeRadial t x) / z) := by
  have i (x : ℝ) : max r (s * x) = s * max (r / s) x := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ _ hs.ne']
  rcases ht.eq_or_lt with h|h
  · have j : (∫ x in Ioi (0 : ℝ), shapeRadial 0 x) = 1 / 3 := by
      rw [shapeRadial, ite_eq_left rfl, setIntegral_indicator measurableSet_Iic,
        Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      norm_num
    rw [← h, j, fermiShape, ite_eq_left rfl, dilate_kernel _ s hr, Real.coe_toNNReal _ hs.le,
      filled_eval hz.le one_pos (by fun_prop)]
    have u : (∫ x in Ioi (0 : ℝ), shapeRadial 0 x / max r (s * x)) =
        ∫ x in Ioc (0 : ℝ) 1, x ^ 2 * (max r (s * (x.toNNReal : ℝ)))⁻¹ := by
      rw [← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      by_cases a : x ∈ Iic (1 : ℝ) <;>
        simp only [shapeRadial, indicator, a, Real.coe_toNNReal _ (mem_Ioi.mp hx).le,
          ↓reduceIte, div_eq_mul_inv, zero_mul]
    rw [u]
    field_simp
  rw [fermiShape, ite_eq_right h.ne', potential_dilate _ hs hr, fermi_field hz h,
    shapeRadial, ite_eq_right h.ne', fermiScale]
  simp_rw [i, mul_comm s (max _ _), div_mul_eq_div_div, integral_div]
  ring

theorem shape_norm_pos (ht : 0 ≤ t) :
    0 < ∫ x in Ioi (0 : ℝ), shapeRadial t x := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, shapeRadial, ite_eq_left rfl, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  simpa only [shapeRadial, ite_eq_right h.ne', fermiScale, div_one] using
    fermi_scale_pos one_pos h (1 - t)

end Zitter.BoundElectron
