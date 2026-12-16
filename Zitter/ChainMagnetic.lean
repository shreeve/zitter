/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPhoton

/-!
# From the signed spectrum to the magnetic moments

The absolute bound uses the inverse spectral mass. It is independent
of r in the magnetic integration and remains valid when the cut density
changes sign. Thus the change of integration order is justified.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


variable (S : Species) (α : ℝ) {v r : ℝ} {n : ℕ}

private def joint (n : ℕ) (v r : ℝ) :=
  2 * (1-r) * (spectrum S α n v / (v + 1 / transfer r))

private theorem joint_bound (n : ℕ) (hv : 0 ≤ v) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖joint S α n v r‖ ≤ 2 * ‖spectrum S α n v‖ := by
  have p := transfer_pos hr
  have q := sub_pos.mpr hr.2
  rw [joint, norm_mul, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2*(1-r)),
    Real.norm_of_nonneg (by positivity : 0 ≤ v + 1 / transfer r)]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (norm_nonneg _) (one_div_pos.mpr p) (le_add_of_nonneg_left hv)) (by positivity)) ?_
  rw [one_div, div_inv_eq_mul, transfer, show 2*(1-r)*(‖spectrum S α n v‖ * (r^2 / (1-r))) =
      2*(‖spectrum S α n v‖ * r^2) by field_simp]
  have b := pow_le_one₀ hr.1.le hr.2.le (n := 2)
  linarith [mul_le_of_le_one_right (norm_nonneg (spectrum S α n v)) b]

private theorem joint_int (n : ℕ) :
    Integrable (Function.uncurry (joint S α n))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have e := spectral_meas S α n
  have j : Measurable (Function.uncurry (joint S α n)) := by
    unfold Function.uncurry joint transfer
    fun_prop
  refine (((spectral_int S α n).norm.const_mul 2).comp_fst _).mono'
    j.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
  exact joint_bound S α n hp.1.1 hp.2

private theorem exchange (n : ℕ) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (∫ r in Ioo (0 : ℝ) 1, joint S α n v r) =
      weight S α n v * VectorMoment.moment (1/v) := by
  rw [VectorMoment.moment, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have p := hr.1
  have a := hv.1
  have q := sub_pos.mpr hr.2
  rw [joint, weight, transfer, one_div, inv_div]
  field_simp

private theorem fold (hn : 0 < n) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ v in Icc (0 : ℝ) 1, joint S α n v r) =
      2 * ((1-r) * response S α (transfer r)^n) := by
  rw [chain_dispersion S α hn (transfer_pos hr), ← mul_assoc, ← integral_const_mul]
  rfl

/-- The static limit of the signed spectrum gives the proposed
magnetic coefficient, with no equality of the masses required. -/
theorem spectral_moment (hn : 0 < n) :
    IntegrableOn (fun v => weight S α n v * VectorMoment.moment (1/v)) (Icc 0 1) ∧
    α/(2*π) * (∫ v in Icc (0 : ℝ) 1, weight S α n v * VectorMoment.moment (1/v)) =
      contribution S α n := by
  have a : (fun v => ∫ r in Ioo (0 : ℝ) 1, joint S α n v r)
      =ᵐ[volume.restrict (Icc 0 1)] fun v => weight S α n v * VectorMoment.moment (1/v) :=
    Cut.interior_ae.mono fun _ hv => exchange S α n hv
  refine ⟨(joint_int S α n).integral_prod_left.congr a, ?_⟩
  rw [← integral_congr_ae a, integral_integral_swap (joint_int S α n),
    setIntegral_congr_fun measurableSet_Ioo (fun _ hr => fold S α hn hr),
    integral_const_mul, chain_rule]
  unfold response
  ring

end Zitter.BubbleChain
