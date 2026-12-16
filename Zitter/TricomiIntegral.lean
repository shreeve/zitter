/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Positive integral for the decaying Kummer solution

In the notation of DLMF 13.4.4 the function below is
Γ(p) U(p, p+q+1, w) for p, w > 0. We need only q ≥ 0.
No identities for special functions are assumed.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {p q w t : ℝ}

/-- Density in the integral for the decaying solution. -/
def tricomiDensity (p q w t : ℝ) := t ^ (p - 1) * (1 + t) ^ q * exp (-w * t)

/-- Unnormalized Tricomi integral, used on the positive parameter domain. -/
def tricomi (p q w : ℝ) := ∫ t in Ioi (0 : ℝ), tricomiDensity p q w t

private theorem big_power (ht : 0 < t) (hq : 0 ≤ q) :
    (1 + t) ^ q ≤ 2 ^ q * (1 + t ^ q) := by
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + t ≤ 2) hq).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hh := Real.rpow_le_rpow (by positivity) (by linarith : 1 + t ≤ 2 * t) hq
    rw [Real.mul_rpow (by norm_num) ht.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity))

private theorem moment {a : ℝ} (ha : -1 < a) (hw : 0 < w) :
    IntegrableOn (fun t : ℝ => t ^ a * exp (-w * t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow ha zero_lt_one hw

theorem tricomi_integrable (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 < w) :
    IntegrableOn (tricomiDensity p q w) (Ioi 0) := by
  have h1 := moment (a := p - 1) (by linarith) hw
  have h2 := moment (a := p - 1 + q) (by linarith) hw
  have hm : Measurable (tricomiDensity p q w) := by unfold tricomiDensity; fun_prop
  apply Integrable.mono' ((h1.add h2).const_mul ((2 : ℝ) ^ q)) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold tricomiDensity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [Pi.add_apply, Real.rpow_add ht']
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (big_power ht' hq)
    (show 0 ≤ t ^ (p - 1) by positivity)) (exp_pos (-w * t)).le
  linarith only [h]

theorem tricomi_pos (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 < w) : 0 < tricomi p q w := by
  have h (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < tricomiDensity p q w x := by
    have hh : 0 < x := hx
    unfold tricomiDensity
    positivity
  have he : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] tricomiDensity p q w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (h x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae he (tricomi_integrable hp hq hw)).mpr
  apply lt_of_lt_of_le (show 0 < volume (Ioi (0 : ℝ)) by simp)
  exact measure_mono fun x hx => ⟨(h x hx).ne', hx⟩

theorem tricomi_next (ht : 0 < t) (p q w : ℝ) :
    tricomiDensity (p + 1) q w t = t * tricomiDensity p q w t := by
  unfold tricomiDensity
  rw [show p + 1 - 1 = (p - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  ring

theorem tricomi_deriv (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 < w) :
    HasDerivAt (tricomi p q) (-tricomi (p + 1) q w) w := by
  let F (x t : ℝ) := tricomiDensity p q x t
  let G (x t : ℝ) := -tricomiDensity (p + 1) q x t
  let B := tricomiDensity (p + 1) q (w / 2)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have h1 (x : ℝ) : Measurable (F x) := by unfold F tricomiDensity; fun_prop
  have h2 : Measurable (G w) := by unfold G tricomiDensity; fun_prop
  have h3 : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (w / 2), ‖G x t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have ht' : 0 < t := ht
    have hx' : w / 2 < x := hx
    unfold G B tricomiDensity
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) ht'.le)) (by positivity)
  have h4 : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (w / 2), HasDerivAt (fun y => F y t) (G x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    have ht' : 0 < t := ht
    refine (((hasDerivAt_id' x).neg.mul_const t).exp.const_mul
      (t ^ (p - 1) * (1 + t) ^ q)).congr_deriv ?_
    unfold G
    rw [tricomi_next ht']
    simp only [tricomiDensity, Pi.neg_apply]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := μ) (bound := B) (Ioi_mem_nhds (by linarith : w / 2 < w))
    (Eventually.of_forall fun x => (h1 x).aestronglyMeasurable) (tricomi_integrable hp hq hw)
    h2.aestronglyMeasurable h3 (tricomi_integrable (by linarith) hq (by positivity)) h4).2
  unfold G at h
  rw [integral_neg] at h
  exact h

end Zitter.MassScale
