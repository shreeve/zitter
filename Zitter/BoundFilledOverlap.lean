/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnFilled
import Zitter.BoundShellProbability

/-!
# The probability weight seen by a uniform sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z A r : ℝ} {P Q : ℝ → ℝ}

/-- Effective charge of the homogeneous sphere, on positive radii. -/
def filledProfile (z A r : ℝ) := z / 2 * (3 * (min r A / A) - (min r A / A) ^ 3)

/-- Interior radial probability weighted by 3/2 times 1 - (r/A)^2. -/
def filledOverlap (A : ℝ) (P Q : ℝ → ℝ) (r : ℝ) :=
  3 / 2 * (1 - (min r A / A) ^ 2) * density P Q r

theorem filled_profile_out (p : 0 < A) (h : A ≤ r) :
    filledProfile z A r = z := by
  rw [filledProfile, min_eq_right h, div_self p.ne']
  ring

theorem filled_profile_eq (hz : 0 < z) (p : 0 < A) (hr : 0 < r) :
    filledProfile z A r = -r * shells (filled z A) r := by
  rcases le_total r A with t|t
  · rw [filledProfile, min_eq_left t, filled_inside hz.le hr t]
    field_simp
  rw [filled_profile_out p t, filled_outside hz.le p t, point]
  field_simp

theorem filled_profile_step (z : ℝ) (p : 0 < A) (n : r ≠ A) :
    HasDerivAt (filledProfile z A) (z / A * (3 / 2 * (1 - (min r A / A) ^ 2))) r := by
  rcases n.lt_or_gt with t|t
  · have d := (hasDerivAt_id' r).div_const A
    refine (show HasDerivAt (filledProfile z A) _ r from
      (((d.const_mul 3).sub (d.pow 3)).const_mul (z / 2)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [gt_mem_nhds t] with s hs
      simp only [filledProfile, min_eq_left hs.le, Pi.sub_apply, Pi.pow_apply]
    simp only [min_eq_left t.le, Nat.cast_ofNat, Nat.reduceSub]
    ring
  rw [min_eq_right t.le, div_self p.ne', one_pow, sub_self, mul_zero, mul_zero]
  refine (hasDerivAt_const _ z).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds t] with s hs using filled_profile_out p hs.le

theorem filled_overlap_int (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (p : 0 < A) :
    let a := orbital (filled z A) m
    IntegrableOn (filledOverlap A a.P a.Q) (Ioi 0) := by
  let a := orbital (filled z A) m
  have f := filled_fit hm hz hu p
  have c : ContinuousOn (filledOverlap A a.P a.Q) (Ioi 0) := by
    have d : ContinuousOn (density a.P a.Q) (Ioi 0) :=
      fun r hr => (f.radial.density_cont hr).continuousWithinAt
    unfold filledOverlap
    have t : Continuous (fun r : ℝ => 3 / 2 * (1 - (min r A / A) ^ 2)) := by fun_prop
    exact t.continuousOn.mul d
  refine Integrable.mono' (f.localized.norm.integrable.const_mul (3 / 2))
    (c.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have t := (div_le_one p).mpr (min_le_right r A)
  have v := div_nonneg (le_min (mem_Ioi.mp hr).le p.le) p.le
  have b := sub_nonneg.mpr (pow_le_one₀ v t (n := 2))
  have g : 0 ≤ density a.P a.Q r := by unfold density; positivity
  rw [filledOverlap, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (sub_le_self _ (sq_nonneg _))) g

theorem filled_virial (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (p : 0 < A) :
    let a := orbital (filled z A) m
    z / A * (∫ r in Ioi (0 : ℝ), filledOverlap A a.P a.Q r) =
      (m * betaMean a.P a.Q - a.E) * weight a.P a.Q := by
  have f := filled_fit hm hz hu p
  refine f.dilation_virial p (H := filledProfile z A) (by unfold filledProfile; fun_prop)
    (fun _ hr => filled_profile_out p hr) (fun _ hr => filled_profile_eq hz p hr)
    (filled_overlap_int hm hz hu p) ?_
  intro r _ n
  exact ⟨_, filled_profile_step z p n, mul_assoc _ _ _⟩

end Zitter.BoundElectron
