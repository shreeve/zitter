/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundArea

/-!
# Truncated charge moments for the energy comparison
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Six times the volume integral of a unit shell's potential excess
over the point source up to radius r. The formula is C1 across the shell
and agrees with the limiting zero value for a central point. -/
def shellArea (r : ℝ) (R : ℝ≥0) : ℝ :=
  (R : ℝ) ^ 2 - positiveSq ((R : ℝ) - r) * ((R : ℝ) + 2 * r) / (R : ℝ)

/-- The accumulated area in the comparison theorem. It is finite for every
positive r without a finite second moment. -/
def volumeExcess (μ : Measure ℝ≥0) (r : ℝ) := (∫ R, shellArea r R ∂μ) / 6

variable {r : ℝ} {R : ℝ≥0}

theorem area_inside (hr : 0 < r) (h : r ≤ (R : ℝ)) :
    shellArea r R = 3 * r ^ 2 - 2 * r ^ 3 / R := by
  rw [shellArea, positiveSq, max_eq_left (sub_nonneg.mpr h)]
  have := hr.trans_le h
  field_simp
  ring

theorem area_outside (h : (R : ℝ) ≤ r) : shellArea r R = (R : ℝ) ^ 2 := by
  simp [shellArea, positiveSq, max_eq_right (sub_nonpos.mpr h)]

theorem area_range (hr : 0 < r) (R : ℝ≥0) :
    0 ≤ shellArea r R ∧ shellArea r R ≤ 3 * r ^ 2 := by
  rcases le_total r (R : ℝ) with h|h
  · rw [area_inside hr h]
    have := hr.trans_le h
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ this).mpr ?_), sub_le_self _ (by positivity)⟩
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r), pow_pos hr 3]
  · rw [area_outside h]
    exact ⟨sq_nonneg _, by
      linarith [pow_le_pow_left₀ (NNReal.coe_nonneg R) h 2, sq_nonneg r]⟩

theorem area_measurable (r : ℝ) : Measurable (shellArea r) := by
  unfold shellArea positiveSq
  fun_prop

theorem area_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    Integrable (shellArea r) μ := by
  apply (integrable_const (3 * r ^ 2)).mono' (area_measurable r).aestronglyMeasurable
  filter_upwards with R
  rw [Real.norm_of_nonneg (area_range hr R).1]
  exact (area_range hr R).2

theorem volume_range (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    0 ≤ volumeExcess μ r ∧ volumeExcess μ r ≤ μ.real univ / 2 * r ^ 2 := by
  have i := integral_mono (area_int μ hr) (integrable_const (3 * r ^ 2))
    (fun R => (area_range hr R).2)
  rw [integral_const, smul_eq_mul] at i
  unfold volumeExcess
  exact ⟨div_nonneg (integral_nonneg (fun R => (area_range hr R).1)) (by norm_num),
    by linarith only [i]⟩

theorem shellArea_derivative (hr : 0 < r) (R : ℝ≥0) :
    HasDerivAt (fun s => shellArea s R) (6 * r * (1 - r / max r (R : ℝ))) r := by
  have d := (positiveSq_deriv ((R : ℝ) - r)).comp r
    ((hasDerivAt_id' r).const_sub (R : ℝ))
  have l := ((hasDerivAt_id' r).const_mul 2).const_add (R : ℝ)
  refine (((d.mul l).div_const (R : ℝ)).const_sub ((R : ℝ) ^ 2)).congr_deriv ?_
  simp only [Function.comp_apply, positiveSq]
  rcases le_total r (R : ℝ) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]
    have := hr.trans_le h
    field_simp
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, div_self hr.ne']
    simp

theorem volume_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    HasDerivAt (volumeExcess μ) (r ^ 2 * (shells μ r - point (μ.real univ) r)) r := by
  let D := fun s : ℝ => fun R : ℝ≥0 => 6 * s * (1 - s / max s (R : ℝ))
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (Ioo_mem_nhds hr (lt_add_one r))
    (Eventually.of_forall (fun x => (area_measurable x).aestronglyMeasurable)) (area_int μ hr)
    (by exact (by unfold D; fun_prop : Measurable (D r)).aestronglyMeasurable)
    (bound := fun _ => 6 * (r + 1)) (by
      filter_upwards with R
      intro s hs
      have h := hs.1
      have i := h.trans_le (le_max_left s (R : ℝ))
      have j := (div_le_one i).mpr (le_max_left s (R : ℝ))
      rw [Real.norm_of_nonneg (show 0 ≤ D s R from
        mul_nonneg (by positivity) (sub_nonneg.mpr j))]
      unfold D
      exact (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (div_nonneg h.le i.le))).trans (by linarith [hs.2]))
    (integrable_const _) (Eventually.of_forall fun R s hs => shellArea_derivative hs.1 R)
  refine (d.2.div_const 6).congr_deriv ?_
  have i : Integrable (fun R : ℝ≥0 => r / max r (R : ℝ)) μ := by
    simpa only [div_eq_mul_inv] using (shell_int μ hr).const_mul r
  unfold D
  rw [integral_const_mul, integral_sub (integrable_const _) i, integral_const, smul_eq_mul,
    ← shell_charge, effective, point]
  field_simp
  ring

end Zitter.BoundElectron
