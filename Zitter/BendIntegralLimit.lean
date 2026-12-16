/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendMoments
import Zitter.BendLimit
import Zitter.ClippedExponential

/-!
# Normalization, spin and second moment in the thin bend limit

The height marginals for number do not have an integrable common
envelope as the bend gets sharper. First transfer the derivative
to the weight, then use dominated convergence on the axial flux.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

theorem bendCorrection_limit (n : ℕ) :
    Tendsto (fun e => ∫ z in Ioi 0, z ^ n * bendCorrection e z) (𝓝[>] 0) (𝓝 0) := by
  have b : Tendsto (fun e => ∫ z in Ioi 0, z ^ n * bendCorrection e z) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ in Ioi 0, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => (2 * exp 2) * (z ^ n * exp (-z)))
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (bendCorrection_moment he n).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he u
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have p := pow_nonneg (show 0 ≤ z from le_of_lt hz) n
      obtain ⟨q,v⟩ := bendCorrection_bound he z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p q), mul_left_comm (2 * _)]
      refine mul_le_mul_of_nonneg_left (v.trans ?_) p
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) zero_le_two) (exp_pos _).le
    · exact (axis_exp_integrable n).const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show 0 < z from hz)).filter_mono nhdsWithin_le_nhds] with e he hu
    rw [bendCorrection_zero he (le_of_lt hu), mul_zero]
  simpa using b

theorem bend_number_limit (hL : 0 < L) :
    Tendsto (fun e => ∫ z in Ioi 0, bendNumber e L z) (𝓝[>] 0) (𝓝 1) := by
  have h := bendCorrection_limit 0
  simp only [pow_zero, one_mul] at h
  have u := h.const_add 1
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hL).filter_mono nhdsWithin_le_nhds] with e he u
  exact (bend_mass_balance he (le_of_lt u)).symm

theorem bend_spin_limit (hL : 0 < L) :
    Tendsto (fun e => ∫ z in Ioi 0, bendFlux e L z) (𝓝[>] 0) (𝓝 (1 - exp (-L))) := by
  simpa only [pow_zero, one_mul, clipped_exp_zero hL.le] using bendFlux_limit_moment hL 0

theorem bend_second_limit (hL : 0 < L) :
    Tendsto (fun e => ∫ z in Ioi 0, z ^ 2 * bendNumber e L z) (𝓝[>] 0)
      (𝓝 (2 * (1 - (L + 1) * exp (-L)))) := by
  have h := ((bendFlux_limit_moment hL 1).const_mul 2).add (bendCorrection_limit 2)
  simp only [pow_one, clipped_exp_first hL.le, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hL).filter_mono nhdsWithin_le_nhds] with e he u
  exact (bend_width_balance he (le_of_lt u)).symm

theorem bend_second_mono (he : 0 < e) (hL : e ≤ L) (ha : L ≤ a) :
    (∫ z in Ioi 0, z ^ 2 * bendNumber e L z) ≤
      ∫ z in Ioi 0, z ^ 2 * bendNumber e a z := by
  rw [bend_width_balance he hL, bend_width_balance he (hL.trans ha)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hi (b : ℝ) : IntegrableOn (fun z => z * bendFlux e b z) (Ioi 0) := by
    simpa using bendFlux_moment he b 1
  apply integral_mono_ae (hi L) (hi a)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact mul_le_mul_of_nonneg_left (bendFlux_mono e z ha) (le_of_lt hz)

end Zitter.SelfField
