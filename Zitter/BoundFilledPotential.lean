/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFilled

/-!
# Moment and potential of a homogeneous sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {z A r : ℝ}

theorem filled_support (hz : 0 ≤ z) (hA : 0 < A) :
    ∀ᵐ R ∂filled z A, R ≤ A.toNNReal := by
  have h : (filled z A).real (Iic A.toNNReal)ᶜ = 0 := by
    rw [measureReal_compl measurableSet_Iic, filled_total hz hA, filled_enclosed hz hA,
      Real.coe_toNNReal _ hA.le, min_self, mul_div_cancel_right₀ _ (pow_ne_zero 3 hA.ne'),
      sub_self]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)

theorem filled_second (hz : 0 ≤ z) (hA : 0 < A) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) (filled z A) ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂filled z A) = z * (3 / 5 * A ^ 2) := by
  constructor
  · refine (integrable_const (A ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [filled_support hz hA] with R hr
    have t : (R : ℝ) ≤ A.toNNReal := hr
    rw [Real.coe_toNNReal _ hA.le] at t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) t 2
  rw [filled_eval hz hA (by fun_prop)]
  have j : EqOn (fun x : ℝ => x ^ 2 * (x.toNNReal : ℝ) ^ 2) (fun x => x ^ 4) (Ioc 0 A) := by
    intro t ht
    dsimp only
    rw [Real.coe_toNNReal _ ht.1.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc j, ← intervalIntegral.integral_of_le hA.le,
    integral_pow]
  norm_num
  field_simp

theorem filled_outside (hz : 0 ≤ z) (hA : 0 < A) (p : A ≤ r) :
    shells (filled z A) r = point z r := by
  rw [shells_outside _ (filled_support hz hA) (by rwa [Real.coe_toNNReal _ hA.le]),
    filled_total hz hA]

theorem filled_inside (hz : 0 ≤ z) (hr : 0 < r) (p : r ≤ A) :
    shells (filled z A) r = -(z / (2 * A) * (3 - (r / A) ^ 2)) := by
  have hA := hr.trans_le p
  rw [shells, filled_eval hz hA (by fun_prop)]
  let F := fun x : ℝ => x ^ 2 * (max r (x.toNNReal : ℝ))⁻¹
  have a : EqOn F (fun x => x ^ 2 * r⁻¹) (Ioc 0 r) := by
    intro x hx
    simp only [F, Real.coe_toNNReal _ hx.1.le, max_eq_left hx.2]
  have b : EqOn F (fun x => x ^ 1) (Ioc r A) := by
    intro x hx
    have t := hr.trans hx.1
    simp only [F, Real.coe_toNNReal _ t.le, max_eq_right hx.1.le]
    field_simp
  have i : IntegrableOn F (Ioc 0 r) :=
    IntegrableOn.congr_fun ((radial_sq_int r).integrable.mul_const r⁻¹) a.symm measurableSet_Ioc
  have j : IntegrableOn F (Ioc r A) := IntegrableOn.congr_fun
    ((continuous_id.pow 1).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    b.symm measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hr.le p, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc i j, setIntegral_congr_fun measurableSet_Ioc a,
    setIntegral_congr_fun measurableSet_Ioc b, integral_mul_const,
    ← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_of_le p, integral_pow,
    integral_pow]
  norm_num
  field_simp
  ring

end Zitter.BoundElectron
