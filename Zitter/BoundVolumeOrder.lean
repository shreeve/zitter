/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundVolumeExcess

/-!
# Comparing charges using a family of truncated second moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z r : ℝ} {A R : ℝ≥0}

/-- A strict area difference at one positive radius rules out equality, even
if the potentials cross at many radii. The comparison uses no wave functions
as inputs. -/
theorem volume_order (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (tot : ν.real univ = μ.real univ)
    (o : ∀ r, 0 < r → volumeExcess μ r ≤ volumeExcess ν r) :
    (orbital μ m).E ≤ (orbital ν m).E ∧
    ((orbital μ m).E = (orbital ν m).E → ∀ r, 0 < r → volumeExcess μ r = volumeExcess ν r) := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm (by rwa [tot]) (by rwa [tot])
  have i := f.area_order g (H := fun r => volumeExcess ν r - volumeExcess μ r)
    (C := ν.real univ / 2) (fun r hr =>
      ⟨sub_nonneg.mpr (o r hr), (sub_le_self _ (volume_range μ hr).1).trans
        (volume_range ν hr).2⟩) (fun r hr => by
          refine ((volume_derivative ν hr).fun_sub (volume_derivative μ hr)).congr_deriv ?_
          rw [tot]
          ring)
  exact ⟨i.1, fun e r hr => (sub_eq_zero.mp (i.2 e r hr)).symm⟩

/-- A single shell with total coupling z. -/
def singleShell (z : ℝ) (R : ℝ≥0) : Measure ℝ≥0 := ENNReal.ofReal z • Measure.dirac R

instance singleShell_finite (z : ℝ) (R : ℝ≥0) : IsFiniteMeasure (singleShell z R) := by
  constructor
  simp [singleShell]

theorem single_total (hz : 0 ≤ z) (R : ℝ≥0) : (singleShell z R).real univ = z := by
  simp [singleShell, measureReal_def, ENNReal.toReal_ofReal hz]

theorem single_eval (hz : 0 ≤ z) (R : ℝ≥0) (F : ℝ≥0 → ℝ) :
    (∫ b, F b ∂singleShell z R) = z * F R := by
  simp [singleShell, integral_smul_measure, ENNReal.toReal_ofReal hz]

theorem single_int (z : ℝ) (R : ℝ≥0) (F : ℝ≥0 → ℝ) :
    Integrable F (singleShell z R) :=
  (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem single_eq_of_ae (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h : ∀ᵐ t ∂μ, t = R) : μ = singleShell (μ.real univ) R := by
  have e : (id : ℝ≥0 → ℝ≥0) =ᵐ[μ] fun _ => R := h
  rw [singleShell, ofReal_measureReal, ← Measure.map_const, ← Measure.map_congr e, Measure.map_id]

theorem area_le_sq (hr : 0 < r) (R : ℝ≥0) : shellArea r R ≤ (R : ℝ) ^ 2 := by
  rw [shellArea]
  apply sub_le_self
  have u : 0 ≤ positiveSq ((R : ℝ) - r) := by
    unfold positiveSq
    rcases le_total r (R : ℝ) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact mul_self_nonneg _
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  positivity

theorem area_sq_eq (hr : 0 < r) (R : ℝ≥0) :
    shellArea r R = (R : ℝ) ^ 2 ↔ (R : ℝ) ≤ r := by
  refine ⟨fun h => ?_, area_outside⟩
  by_contra! i
  rw [shellArea, positiveSq, max_eq_left (sub_nonneg.mpr i.le)] at h
  have k := sub_pos.mpr i
  have u := hr.trans i
  exact (sub_lt_self ((R : ℝ) ^ 2)
    (show 0 < ((R : ℝ) - r) * ((R : ℝ) - r) * ((R : ℝ) + 2 * r) / R by
      positivity)).ne h

end Zitter.BoundElectron
