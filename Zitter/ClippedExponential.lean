/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendProfiles

/-!
# Two elementary integrals for the limiting profile

Integrate the truncated exponential and its first moment on the
positive axis by differentiating their elementary primitives.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

theorem clipped_exp_zero (hL : 0 ≤ L) :
    (∫ z in Ioc 0 L, exp (-z)) = 1 - exp (-L) := by
  have h (x : ℝ) : HasDerivAt (fun z : ℝ => -exp (-z)) (exp (-x)) x := by
    convert (hasDerivAt_id' x).neg.exp.neg using 1
    simp
  have c : Continuous (fun z : ℝ => exp (-z)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h x) (c.intervalIntegrable _ _)]
  norm_num
  ring

theorem clipped_exp_first (hL : 0 ≤ L) :
    (∫ z in Ioc 0 L, z * exp (-z)) = 1 - (L + 1) * exp (-L) := by
  have h (x : ℝ) : HasDerivAt (fun z : ℝ => -(z + 1) * exp (-z)) (x * exp (-x)) x := by
    have d := hasDerivAt_id' x
    convert (d.add_const 1).neg.mul d.neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have c : Continuous (fun z : ℝ => z * exp (-z)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h x) (c.intervalIntegrable _ _)]
  norm_num
  ring

end Zitter.SelfField
