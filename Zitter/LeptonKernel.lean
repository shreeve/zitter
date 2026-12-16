/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronPair
import Zitter.HadronKernel

/-!
# One polarization loop of any lepton mass

Let d be the squared external-to-internal lepton mass ratio. Express the
cut integral in terms of the same normalized kernel as hadronic polarization.
This normalization makes the small-d expansion uniform even at unit speed.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Set Real MeasureTheory VectorMoment Hadronic

variable {z d : ℝ}

/-- Inverse pair invariant, in units of the squared internal mass. -/
def inversePair (z : ℝ) := (1-z^2)/4

/-- Polynomial part of the spin-weighted pair spectrum. -/
def numerator (z : ℝ) := z^2*(3-z^2)

/-- Coefficient of (α/π)² for one species with mass ratio squared d. -/
def lepton (d : ℝ) :=
  ∫ z : ℝ in Ioo 0 1, spectral z / 6 * moment (pairRatio z / d)

theorem inverse_range (hz : z ∈ Ioo (0 : ℝ) 1) : inversePair z ∈ Ioc (0 : ℝ) (1/4) :=
  ⟨div_pos (speed_gap hz) (by norm_num), by unfold inversePair; nlinarith [sq_nonneg z]⟩

theorem numerator_pos (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < numerator z :=
  mul_pos (sq_pos_of_pos hz.1) (by linarith [speed_gap hz])

theorem lepton_factor (hd : 0 < d) (hz : z ∈ Ioo (0 : ℝ) 1) :
    spectral z / 6 * moment (pairRatio z / d) =
      d/36 * (numerator z * weight (d*inversePair z)) := by
  have p := (inverse_range hz).1
  have b := speed_gap hz
  have e : 1/(d * inversePair z) = pairRatio z / d := by
    unfold inversePair pairRatio
    field_simp
  rw [weight_moment (mul_pos hd p), e]
  unfold spectral numerator inversePair
  field_simp
  ring

/-- The normalized cut formula has a bounded weight even as z tends to 1. -/
theorem lepton_reduced (hd : 0 < d) :
    lepton d = d/36 * ∫ z : ℝ in Ioo 0 1, numerator z * weight (d*inversePair z) := by
  rw [lepton, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hz => lepton_factor hd hz)

theorem reduced_integrable (hd : 0 < d) :
    IntegrableOn (fun z => numerator z * weight (d*inversePair z)) (Ioo 0 1) := by
  have h : Continuous numerator := by unfold numerator; fun_prop
  have c : Continuous (fun z => d*inversePair z) := by unfold inversePair; fun_prop
  refine ((h.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self).mono'
    ((h.measurable.mul (weight_measurable.measurable.comp c.measurable))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have w := weight_range (mul_pos hd (inverse_range hz).1).le
  have n := (numerator_pos hz).le
  exact (Real.norm_of_nonneg (mul_nonneg n w.1)).trans_le (mul_le_of_le_one_right n w.2)

theorem lepton_integrable (hd : 0 < d) :
    IntegrableOn (fun z => spectral z * moment (pairRatio z / d)) (Ioo 0 1) := by
  refine ((reduced_integrable hd).const_mul (d/6)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  linarith only [lepton_factor hd hz]

end Zitter.ElectronLoop
