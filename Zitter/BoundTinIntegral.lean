/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinDual

/-!
# Integrating the radius-only majorant
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z t p R : ℝ}

theorem tin_core_int (m z : ℝ) (hp : 0 < p) (hR : 0 < R) :
    IntegrableOn (tinCore m z p) (Ioc 0 R) ∧
    (∫ r in Ioc 0 R, tinCore m z p r) = R ^ p * (0.12 / p + 3 * (m * z * R) / (p + 1)) := by
  have a := single_power hp hR.le
  have b := single_power (by linarith : 0 < p + 1) hR.le
  rw [add_sub_cancel_right] at b
  have e : EqOn (tinCore m z p) (fun r => 0.12 * r ^ (p - 1) + 3 * (m * z) * r ^ p)
      (Ioc 0 R) := by
    intro r hr
    have u := hr.1
    simp only [tinCore, rpow_sub_one u.ne']
    field_simp
  have i := a.1.integrable.const_mul 0.12
  have j := b.1.integrable.const_mul (3 * (m * z))
  refine ⟨IntegrableOn.congr_fun (i.add j) e.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc e, integral_add i j, integral_const_mul,
    integral_const_mul, a.2, b.2, rpow_add_one hR.ne']
  ring

theorem tin_area_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (b : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3 * R ^ 2)) :
    IntegrableOn (fun r => missing (μ.real univ) (shells μ) r * r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), missing (μ.real univ) (shells μ) r * r) ≤ μ.real univ * (R ^ 2 / 2) := by
  have t := missing_moment μ (by norm_num : (0 : ℝ) < 2) (by simpa only [rpow_two] using i)
  unfold electricMoment rawMoment at t
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two] at t
  exact ⟨t.1, by linarith only [t.2, b]⟩

theorem tin_integral (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (m : ℝ) (hR : 0 < R)
    (hp : 0 < p)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (b : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3 * R ^ 2)) :
    let z := μ.real univ
    IntegrableOn (tinDual m z R p (shells μ)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), tinDual m z R p (shells μ) r) ≤
      z * (R ^ p * (0.12 / p + 3 * (m * z * R) / (p + 1))) := by
  let z := μ.real univ
  let a := 0.127575 / R ^ (2 - p)
  have y := tin_area_int μ i b
  have t := tin_core_int m z hp hR
  have s := single_power (by norm_num : (0 : ℝ) < 2) hR.le
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two] at s
  have d := s.1.integrable.const_mul a
  have j : IntegrableOn (fun r => tinCore m z p r - a * r) (Ioc 0 R) :=
    t.1.integrable.sub d
  have k := (j.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)
  have h := y.1.integrable.const_mul a
  refine ⟨h.add (k.integrable.const_mul z), ?_⟩
  change (∫ r in Ioi (0 : ℝ), a * (missing z (shells μ) r * r) + z *
      (Ioc 0 R).indicator (fun t => tinCore m z p t - a * t) r) ≤
    z * (R ^ p * (0.12 / p + 3 * (m * z * R) / (p + 1)))
  rw [integral_add h (k.integrable.const_mul z), integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    integral_sub t.1 d, integral_const_mul, s.2, t.2]
  have o : 0 ≤ a := by unfold a; positivity
  have l := mul_le_mul_of_nonneg_left y.2 o
  unfold z
  linarith only [l]

theorem tin_scale (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (hR : 0 < R) (e : m * z * R = 0.002525) :
    z * R ^ (2 * root z) / (m * radialMass m z) =
      2 * z ^ 2 * (0.00505 : ℝ) ^ (2 * root z) / Gamma (2 * root z + 1) := by
  have l := root_pos hz hu
  have a : 0 < 2 * (m * z) := by positivity
  have b : 0 < Gamma (2 * root z + 1) := by positivity
  rw [show (0.00505 : ℝ) = 2 * (m * z) * R by linarith, Real.mul_rpow a.le hR.le,
    radialMass, one_div, Real.inv_rpow a.le, rpow_add_one a.ne']
  field_simp

end Zitter.BoundElectron
