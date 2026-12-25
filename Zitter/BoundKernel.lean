/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFirstOrder

/-!
# The missing-charge integral of a single spherical shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {s R r : ℝ}

/-- Contribution of the unit shell at radius R to the missing-charge moment. -/
def unitKernel (s : ℝ) (R : ℝ≥0) (r : ℝ) := (1 - r / max r (R : ℝ)) * r ^ (s - 1)

theorem unitKernel_nonneg (s : ℝ) (R : ℝ≥0) (hr : 0 < r) : 0 ≤ unitKernel s R r :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one (hr.trans_le (le_max_left _ _))).mpr
    (le_max_left _ _))) (by positivity)

theorem single_power (hs : 0 < s) (hr : 0 ≤ R) :
    IntegrableOn (fun r => r ^ (s - 1)) (Ioc 0 R) ∧
    (∫ r in Ioc (0 : ℝ) R, r ^ (s - 1)) = R ^ s / s := by
  have h : -1 < s - 1 := by linarith
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (intervalIntegral.intervalIntegrable_rpow' h)
  rw [← intervalIntegral.integral_of_le hr, integral_rpow (Or.inl h),
    sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem shell_power (hs : 0 < s) (R : ℝ≥0) :
    IntegrableOn (unitKernel s R) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), unitKernel s R r) = (R : ℝ) ^ s / (s * (s + 1)) := by
  let F := fun r : ℝ => r ^ (s - 1) - r ^ s / (R : ℝ)
  have r₀ := NNReal.coe_nonneg R
  have x := single_power hs r₀
  have y := single_power (by linarith : 0 < s + 1) r₀
  rw [add_sub_cancel_right] at y
  have j : IntegrableOn F (Ioc 0 (R : ℝ)) := x.1.integrable.sub (y.1.integrable.div_const _)
  have e : EqOn (unitKernel s R) ((Ioc 0 (R : ℝ)).indicator F) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    rw [unitKernel]
    rcases le_or_gt r (R : ℝ) with h|h
    · rw [max_eq_right h, indicator_of_mem (mem_Ioc.mpr ⟨hr, h⟩)]
      unfold F
      rw [Real.rpow_sub_one hr.ne']
      have := hr.trans_le h
      field_simp
    rw [max_eq_left h.le, div_self hr.ne', sub_self, zero_mul, indicator_of_notMem
      (show r ∉ Ioc 0 (R : ℝ) from fun w => h.not_ge w.2)]
  refine ⟨IntegrableOn.congr_fun (j.integrable_indicator measurableSet_Ioc).integrableOn
    e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  unfold F
  rw [integral_sub x.1 (y.1.integrable.div_const _), integral_div, x.2, y.2,
    Real.rpow_add_of_nonneg r₀ hs.le zero_le_one, Real.rpow_one]
  rcases r₀.eq_or_lt with a|a
  · simp [← a, Real.zero_rpow hs.ne']
  field_simp
  ring

end Zitter.BoundElectron
