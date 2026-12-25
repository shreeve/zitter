/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMinorant

/-!
# Fourth-moment control without a cutoff in nuclear radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {w r : ℝ} {H : ℝ≥0}

def secondArea (μ : Measure ℝ≥0) (r : ℝ) := (∫ R, nestedArea r R ∂μ) / 6

theorem secondArea_deriv (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    HasDerivAt (secondArea μ) (r * volumeExcess μ r) r := by
  let D := fun s : ℝ => fun R : ℝ≥0 => s * shellArea s R
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (Ioo_mem_nhds hr (lt_add_one r))
    (Eventually.of_forall (fun x => (nested_measurable x).aestronglyMeasurable))
    (nested_int μ hr) (((area_int μ hr).const_mul r).aestronglyMeasurable)
    (bound := fun _ => 3 * (r + 1) ^ 3) (by
      filter_upwards with R
      intro s hs
      have v := hs.1
      have k := area_range v R
      rw [Real.norm_of_nonneg (show 0 ≤ D s R from mul_nonneg v.le k.1)]
      unfold D
      linarith only [mul_le_mul_of_nonneg_left k.2 v.le, pow_le_pow_left₀ v.le hs.2.le 3])
    (integrable_const _) (Eventually.of_forall fun R s hs => nested_derivative hs.1 R)
  refine (d.2.div_const 6).congr_deriv ?_
  rw [volumeExcess, ← mul_div_assoc, ← integral_const_mul]

theorem secondArea_range (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    0 ≤ secondArea μ r ∧ secondArea μ r ≤ μ.real univ / 6 * r ^ 4 := by
  have i := integral_mono (nested_int μ hr) (integrable_const (r ^ 4))
    (fun R => (nested_range hr R).2)
  rw [integral_const, smul_eq_mul] at i
  exact ⟨div_nonneg (integral_nonneg (fun R => (nested_range hr R).1)) (by norm_num),
    by unfold secondArea; linarith only [i]⟩

theorem fourth_area (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 4) μ)
    (a : w * (H : ℝ) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (b : (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂μ) ≤ w * (H : ℝ) ^ 4) (hr : 0 < r) :
    secondArea (endpoints (μ.real univ) w H) r ≤ secondArea μ r := by
  let s := max r (H : ℝ)
  have t : r ≤ s := le_max_left _ _
  have c := minorant_coeffs hr t
  have x := i.const_mul (nestedLinear r s)
  have y := j.const_mul (nestedQuadratic r s)
  have u : Integrable (fun R => minorant r R s) μ := x.sub y
  have d := integral_mono u (nested_int μ hr) (minorant_le hr t)
  unfold minorant at d
  rw [integral_sub x y, integral_const_mul, integral_const_mul] at d
  rw [secondArea, endpoints_eval p q, nested_outside (by simpa using hr.le),
    ← minorant_contact hr H, secondArea]
  simp only [minorant, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, mul_zero, zero_div, sub_zero, zero_add]
  linarith only [d, mul_le_mul_of_nonneg_left a c.1, mul_le_mul_of_nonneg_left b c.2]

end Zitter.BoundElectron
