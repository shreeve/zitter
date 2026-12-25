/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaField

/-!
# Two-sided power estimates for the probability at the continuum edge
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem polar_density (k : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    density (large k F) (small k F) r = exp (2 * logLength k F r) := by
  rw [density,large,small,two_mul,exp_add]
  linear_combination exp (logLength k F r) ^ 2 * sin_sq_add_cos_sq (F r)

theorem EdgeShot.above (f : EdgeShot k n V F) (i : a < 2 * power k) :
    ∀ᶠ r in atTop, r ^ a ≤ density (large k F) (small k F) r := by
  have d (r : ℝ) (hr : 0 < r) :=
    ((hasDerivAt_log hr.ne').mul_const a).sub ((length_step f.step hr).const_mul 2)
  have t : Tendsto (fun r => r * (r⁻¹ * a - 2 * lengthSlope k F r)) atTop
      (𝓝 (a - 2 * power k)) := by
    apply ((f.slope.const_mul 2).const_sub a).congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  have h := logarithmic_sink d t (sub_neg.mpr i)
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_le_atBot 0)] with r hr p
  rw [polar_density,rpow_def_of_pos hr,exp_le_exp]
  exact sub_nonpos.mp p

theorem EdgeShot.below (f : EdgeShot k n V F) (i : 2 * power k < a) :
    ∀ᶠ r in atTop, density (large k F) (small k F) r ≤ r ^ a := by
  have d (r : ℝ) (hr : 0 < r) :=
    ((length_step f.step hr).const_mul 2).sub ((hasDerivAt_log hr.ne').mul_const a)
  have t : Tendsto (fun r => r * (2 * lengthSlope k F r - r⁻¹ * a)) atTop
      (𝓝 (2 * power k - a)) := by
    apply ((f.slope.const_mul 2).sub_const a).congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  have h := logarithmic_sink d t (sub_neg.mpr i)
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_le_atBot 0)] with r hr p
  rw [polar_density,rpow_def_of_pos hr,exp_le_exp]
  exact sub_nonpos.mp p

end Zitter.BoundElectron.Parity
