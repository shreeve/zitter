/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorCertificate

/-!
# A certified bracket for the optimal lower constant

One polynomial, two endpoint integrals and one residual give a uniform bracket
on a continuum. No numerical quadrature, mass grid or optimization oracle enters.
-/

noncomputable section
namespace Zitter.VectorMoment
open Set Real MeasureTheory Filter Topology

variable {s z r : ℝ}
open Zitter.VectorMoment.Poly Certificate

private theorem reciprocal_lower {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (p : ℝ) :
    w * (2*p - d*p^2) ≤ w / d := by
  rw [le_div_iff₀ hd]
  linarith [mul_nonneg hw (sq_nonneg (1-d*p))]

private theorem reciprocal_upper {d w : ℝ} (hd : 1 / 4 ≤ d) (hw : 0 ≤ w) (p : ℝ) :
    w / d ≤ w * (2*p - d*p^2) + 4*w*(1-d*p)^2 := by
  rw [div_le_iff₀ (by linarith : 0 < d)]
  linarith [mul_nonneg (mul_nonneg hw (sq_nonneg (1-d*p))) (sub_nonneg.mpr hd)]

private theorem lower_pointwise (hz : z ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1-z) * value (lower light) r + z * value (lower heavy) r ≤ density z r := by
  have hw : 0 ≤ 2*r^2*(1-r) := mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le)
  rw [density, lower_eval, lower_eval, light_eval, heavy_eval]
  apply le_trans (le_of_eq _) (reciprocal_lower (mix_pos hz hr) hw (value trial r))
  unfold mixDen
  ring

private theorem upper_pointwise (hr : r ∈ Ioo (0 : ℝ) 1) :
    density testPoint r ≤ value upper r := by
  have hw : 0 ≤ 2*r^2*(1-r) := mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le)
  have hd : 1/4 ≤ mixDen testPoint r := by
    norm_num [mixDen, testPoint]
    nlinarith [sq_nonneg (167226543*r - 44257819)]
  rw [density, upper_eval, lower_eval, sample_eval]
  exact reciprocal_upper hd hw (value trial r)

/-- The lower bound holds throughout the closed compactified mass range. -/
theorem ratio_lower (hz : z ∈ Icc (0 : ℝ) 1) : 0.5096691413 < ratio z := by
  have a := (value_integrable (lower light)).const_mul (1-z)
  have b := (value_integrable (lower heavy)).const_mul z
  have e : (∫ r : ℝ in Ioo 0 1,
      (1-z) * value (lower light) r + z * value (lower heavy) r) ≤ ratio z := by
    apply integral_mono_ae (a.add b) (density_integrable hz)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using lower_pointwise hz hr
  rw [integral_add a b, integral_const_mul, integral_const_mul, value_integral, value_integral] at e
  have l : 0.5096691413 < (area (lower light) 0 : ℝ) := by
    have t := Rat.cast_lt (K := ℝ) |>.mpr light_check
    norm_num at t ⊢
    exact t
  have u : 0.5096691413 < (area (lower heavy) 0 : ℝ) := by
    have t := Rat.cast_lt (K := ℝ) |>.mpr heavy_check
    norm_num at t ⊢
    exact t
  apply lt_of_lt_of_le _ e
  rcases hz.1.eq_or_lt with eq|pos
  · subst z; simpa using l
  · linarith [mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr hz.2),
      mul_lt_mul_of_pos_left u pos]

theorem test_interior : (testPoint : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [testPoint]

/-- Any proposed lower constant ≥ 0.5096691414 fails at this single mass. -/
theorem ratio_test : ratio testPoint < 0.5096691414 := by
  have e : ratio testPoint ≤ ∫ r : ℝ in Ioo 0 1, value upper r := by
    apply integral_mono_ae (density_integrable (Ioo_subset_Icc_self test_interior))
      (value_integrable upper)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using upper_pointwise hr
  rw [value_integral] at e
  apply e.trans_lt
  have t := Rat.cast_lt (K := ℝ) |>.mpr upper_check
  norm_num at t ⊢
  exact t

end Zitter.VectorMoment
