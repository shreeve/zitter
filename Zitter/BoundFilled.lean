/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCrossingOrder

/-!
# The volume measure of a ball of uniform positive charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal ENNReal

/-- A filled sphere of outer radius A and total coupling z. We use A > 0.
The factor r^2 is the volume element in the radial charge law. -/
def filled (z A : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal (3 * z / A ^ 3) •
    ((volume.restrict (Ioc (0 : ℝ) A)).withDensity
      (fun r => ENNReal.ofReal (r ^ 2))).map Real.toNNReal

variable {z A : ℝ}

theorem radial_sq_int (A : ℝ) : IntegrableOn (fun r : ℝ => r ^ 2) (Ioc 0 A) :=
  (continuous_id.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

instance filled_finite (z A : ℝ) : IsFiniteMeasure (filled z A) := by
  have i : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) A)).withDensity
      (fun r => ENNReal.ofReal (r ^ 2))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (radial_sq_int A) (Eventually.of_forall (fun r =>
        sq_nonneg r))]
    exact ENNReal.ofReal_lt_top
  constructor
  rw [filled, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem filled_eval (hz : 0 ≤ z) (hA : 0 < A) {F : ℝ≥0 → ℝ} (h : Measurable F) :
    (∫ R, F R ∂filled z A) = 3 * z / A ^ 3 *
      ∫ r in Ioc (0 : ℝ) A, r ^ 2 * F r.toNNReal := by
  rw [filled, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map measurable_real_toNNReal.aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem filled_total (hz : 0 ≤ z) (hA : 0 < A) : (filled z A).real univ = z := by
  have h := filled_eval hz hA (measurable_const (a := (1 : ℝ)))
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [h, ← intervalIntegral.integral_of_le hA.le, integral_pow]
  norm_num
  field_simp

theorem filled_enclosed (hz : 0 ≤ z) (hA : 0 < A) (R : ℝ≥0) :
    (filled z A).real (Iic R) = z * (min A (R : ℝ)) ^ 3 / A ^ 3 := by
  have i := filled_eval hz hA ((measurable_const (a := (1 : ℝ))).indicator
    (measurableSet_Iic (a := R)))
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one] at i
  have p := le_min hA.le (NNReal.coe_nonneg R)
  have e : EqOn (fun r : ℝ => r ^ 2 * (Iic R).indicator (fun _ => (1 : ℝ)) r.toNNReal)
      ((Iic (R : ℝ)).indicator (fun r => r ^ 2)) (Ioc 0 A) := by
    intro r hr
    have k : r.toNNReal ∈ Iic R ↔ r ∈ Iic (R : ℝ) := by
      change (r.toNNReal : ℝ) ≤ R ↔ r ≤ R
      rw [Real.coe_toNNReal _ hr.1.le]
    dsimp only
    by_cases j : r ∈ Iic (R : ℝ)
    · rw [indicator_of_mem j, indicator_of_mem (k.mpr j), mul_one]
    rw [indicator_of_notMem j, indicator_of_notMem (mt k.mp j), mul_zero]
  rw [i, setIntegral_congr_fun measurableSet_Ioc e, setIntegral_indicator measurableSet_Iic,
    show Ioc 0 A ∩ Iic (R : ℝ) = Ioc 0 (min A (R : ℝ)) by ext; simp,
    ← intervalIntegral.integral_of_le p, integral_pow]
  norm_num
  ring

end Zitter.BoundElectron
