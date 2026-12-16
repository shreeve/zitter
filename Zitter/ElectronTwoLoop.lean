/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronExpansion

/-!
# The equal-mass two-loop vacuum-polarization contribution

Evaluate the on-shell subtracted polarization insertion on the magnetic
integration path. This is a separately identifiable part of fourth-order
QED. Other fourth-order diagrams are required for the full coefficient.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Set Real MeasureTheory MassScale

/-- The spacelike insertion in units (α/π)². -/
def insertion (r : ℝ) := (1-r) / 3 * vpLog (transfer r)

private def piece (n : ℕ) (r : ℝ) := coeff n / 3 * (r^(n+1) * (1-r))

private theorem piece_area (n : ℕ) :
    (∫ r : ℝ in Ioo 0 1, piece n r) = term n := by
  unfold piece term
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, beta]
  push_cast
  ring

private theorem piece_abs (n : ℕ) :
    (∫ r : ℝ in Ioo 0 1, ‖piece n r‖) = term n := by
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) (piece_area n)
  intro r hr
  exact Real.norm_of_nonneg (mul_nonneg (div_nonneg (coeff_nonneg n) (by norm_num))
    (mul_nonneg (pow_nonneg hr.1.le _) (sub_nonneg.mpr hr.2.le)))

private theorem insertion_series {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n => piece n r) (insertion r) := by
  refine ((polarization_series hr).mul_left ((1-r)/3)).congr_fun ?_
  intro n
  unfold piece
  ring

/-- Exact value of the subtracted vacuum-polarization insertion. Absolute
summability of the integrated terms justifies the interchange. -/
theorem insertion_exact :
    (∫ r : ℝ in Ioo 0 1, insertion r) = 119/36 - π^2/3 := by
  have i (n : ℕ) : IntegrableOn (piece n) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((show Continuous (piece n) by unfold piece; fun_prop).intervalIntegrable _ _)
  have h : Summable (fun n => ∫ r : ℝ in Ioo 0 1, ‖piece n r‖) := by
    simp_rw [piece_abs]
    exact series_sum.summable
  have t := hasSum_integral_of_summable_integral_norm i h
  simp_rw [piece_area] at t
  refine Eq.trans ?_ (t.unique series_sum)
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hr => (insertion_series hr).tsum_eq.symm)

theorem coefficient_range : 119/36 - π^2/3 ∈ Ioo (0.01568742185 : ℝ) 0.01568742187 := by
  have hi := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2
  have lo := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2
  constructor <;> linarith

theorem insertion_integrable : IntegrableOn insertion (Ioo 0 1) := by
  by_contra h
  have z := insertion_exact.symm.trans (integral_undef h)
  linarith [coefficient_range.1]

end Zitter.ElectronLoop
