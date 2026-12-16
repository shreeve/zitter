/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEdge

/-!
# The local majorant at every point of a spectral cut

After subtracting a half-Hoelder density at v, the only majorant needed
is 1 / sqrt(|u-v|). Its integral is bounded uniformly, even as v approaches
an endpoint.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


private def spike (x : ℝ) := (√|x|)⁻¹

private theorem right :
    IntervalIntegrable spike volume 0 1 ∧ (∫ x in (0:ℝ)..1, spike x) = 2 := by
  have e : EqOn spike (fun x => x ^ (-(1/2):ℝ)) (Icc 0 1) := by
    intro x hx
    simp only [spike, abs_of_nonneg hx.1, sqrt_eq_rpow, Real.rpow_neg hx.1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have j := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2)))
    exact j.congr_fun e.symm measurableSet_Icc
  rw [intervalIntegral.integral_congr (show EqOn spike (fun x => x ^ (-(1/2):ℝ)) (uIcc 0 1)
    by rw [uIcc_of_le zero_le_one]; exact e), integral_rpow (Or.inl (by norm_num))]
  norm_num

private theorem both :
    IntervalIntegrable spike volume (-1) 1 ∧ (∫ x in (-1:ℝ)..1, spike x) = 4 := by
  have rev : (fun u => spike (-u)) = spike := by funext x; simp [spike]
  have i := (IntervalIntegrable.iff_comp_neg).mp right.1
  rw [rev, neg_zero] at i
  have j := intervalIntegral.integral_comp_neg (a := 0) (b := 1) spike
  rw [rev, neg_zero] at j
  exact ⟨i.symm.trans right.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals i.symm right.1, ← j, right.2]
    norm_num⟩

theorem root_bound {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun u => (√|u-v|)⁻¹) (Icc 0 1) ∧
    (∫ u in Icc (0 : ℝ) 1, (√|u-v|)⁻¹) ≤ 4 := by
  change IntegrableOn (fun u => spike (u-v)) (Icc 0 1) ∧
    (∫ u in Icc (0 : ℝ) 1, spike (u-v)) ≤ 4
  constructor
  · have h := both.1.comp_sub_right v
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith :
      -1+v ≤ 1+v)).mp h).mono_set
      (Icc_subset_Icc (by linarith [hv.2]) (by linarith [hv.1]))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right, ← both.2]
  refine intervalIntegral.integral_mono_interval (by linarith [hv.2]) (by linarith)
    (by linarith [hv.1]) ?_ both.1
  exact Eventually.of_forall fun _ => inv_nonneg.mpr (sqrt_nonneg _)

end Cut

end Zitter.BubbleChain
