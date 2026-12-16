/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronDispersion
import Zitter.ElectronPair
import Zitter.VectorMoment

/-!
# Integrating over the pair spectrum

The spectral weight alone has a pole at unit speed. The massive-vector
response cancels it. Swapping the pair and vertex integrals gives the
spacelike insertion whose exact evaluation uses the Basel sum.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set MeasureTheory VectorMoment MassScale

variable {z r d : ℝ}

private def joint (d z r : ℝ) := (1-r)/3 * response (d*transfer r) z

private theorem bound (hd : 0 < d) (hz : z ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    joint d z r ∈ Icc (0 : ℝ) (d/4) := by
  have a := speed_gap hz
  have b := speed_gap hr
  have t := mul_pos hd (transfer_pos hr)
  have c := sub_pos.mpr hr.2
  have h : 0 < 3-z^2 := by linarith
  have e : response (d*transfer r) z ≤ d*transfer r * 3/4 := by
    unfold response
    have q : 4 ≤ 4+d*transfer r*(1-z^2) := le_add_of_nonneg_right (mul_pos t a).le
    have l : z^2*(3-z^2) ≤ 3 := by nlinarith
    apply div_le_div₀ (by positivity) _ (by norm_num) q
    linarith [mul_le_mul_of_nonneg_left l t.le]
  refine ⟨by unfold joint response; positivity,
    (mul_le_mul_of_nonneg_left e (show 0 ≤ (1-r)/3 by positivity)).trans ?_⟩
  have w : (1-r)/3 * (d*transfer r * 3/4) = d*r^2/4 := by unfold transfer; field_simp
  linarith [mul_pos hd b]

private theorem joint_integrable (hd : 0 < d) :
    Integrable (Function.uncurry (joint d))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have m : Measurable (Function.uncurry (joint d)) := by
    unfold Function.uncurry joint response transfer
    fun_prop
  refine (integrable_const (d/4 : ℝ)).mono' m.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  obtain ⟨l,u⟩ := bound hd hp.1 hp.2
  exact (Real.norm_of_nonneg l).trans_le u

private theorem as_vector (hd : 0 < d) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫ r : ℝ in Ioo 0 1, joint d z r) = spectral z / 6 * moment (pairRatio z / d) := by
  unfold moment
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  have a := speed_gap hz
  have b := sub_pos.mpr hr.2
  have c : 0 < 4 + d*transfer r*(1-z^2) := by have := transfer_pos hr; positivity
  have u : 0 < r^2 + 4/(1-z^2)/d*(1-r) := by positivity
  unfold joint response spectral pairRatio
  field_simp
  unfold transfer
  field_simp
  ring

private theorem as_log (hd : 0 < d) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ z : ℝ in Ioo 0 1, joint d z r) = (1-r)/3 * vpLog (d*transfer r) := by
  rw [← polarization_dispersion (mul_pos hd (transfer_pos hr)).le, ← integral_const_mul]
  rfl

/-- Convert the massive spectrum to a spacelike polarization integral
for every positive squared mass ratio, with convergence at the endpoints. -/
theorem spectral_log (hd : 0 < d) :
    IntegrableOn (fun r => (1-r)/3 * vpLog (d*transfer r)) (Ioo 0 1) ∧
    (∫ z : ℝ in Ioo 0 1, spectral z / 6 * moment (pairRatio z / d)) =
      ∫ r : ℝ in Ioo 0 1, (1-r)/3 * vpLog (d*transfer r) := by
  have e := setIntegral_congr_fun (μ := volume) measurableSet_Ioo (fun _ hz => as_vector hd hz)
  constructor
  · apply (joint_integrable hd).integral_prod_right.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact as_log hd hr
  · rw [← e, integral_integral_swap (joint_integrable hd)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hr => as_log hd hr

/-- Integrability of the combined pair and magnetic response. -/
theorem pair_integrable :
    IntegrableOn (fun z => spectral z * moment (pairRatio z)) (Ioo 0 1) := by
  refine ((joint_integrable one_pos).integral_prod_left.const_mul 6).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  simp only [Function.uncurry_apply_pair, as_vector one_pos hz, div_one]
  ring

/-- Exact pair-spectrum integral including the two spin-dependent
normalization factors from the outer vertex and inner polarization. -/
theorem spectral_exact :
    (∫ z : ℝ in Ioo 0 1, spectral z / 6 * moment (pairRatio z)) = 119/36 - π^2/3 := by
  have h := (spectral_log one_pos).2
  simp only [div_one, one_mul] at h
  exact h.trans insertion_exact

end Zitter.ElectronLoop
