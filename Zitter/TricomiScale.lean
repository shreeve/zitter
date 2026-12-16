/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiRoot

/-!
# Normalization of the Tricomi solution at large inverse coupling

The change of variable u = wt moves the exponential off the parameter.
The resulting integral converges by domination with the density at w = 1.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {p q w : ℝ}

private def scaledDensity (p q w t : ℝ) :=
  t ^ (p - 1) * (1 + w⁻¹ * t) ^ q * exp (-t)

private theorem scaled_density (hw : 0 < w) (p q : ℝ) :
    w ^ p * tricomi p q w = ∫ t in Ioi (0 : ℝ), scaledDensity p q w t := by
  have hi := integral_comp_mul_left_Ioi (tricomiDensity p q w) 0 (inv_pos.mpr hw)
  rw [mul_zero, inv_inv, smul_eq_mul] at hi
  rw [tricomi, show w ^ p = w ^ (p - 1) * w by rw [Real.rpow_sub_one hw.ne']; field_simp]
  rw [mul_assoc, ← hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  unfold scaledDensity tricomiDensity
  dsimp only
  rw [Real.mul_rpow (inv_pos.mpr hw).le hp.le, Real.inv_rpow hw.le,
    show -w * (w⁻¹ * t) = -t by field_simp]
  have h : 0 < w ^ (p - 1) := by positivity
  field_simp

theorem tricomi_scale (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (fun w => w ^ p * tricomi p q w) atTop (𝓝 (tricomi p 0 1)) := by
  have hy : Tendsto (fun w => ∫ t in Ioi (0 : ℝ), scaledDensity p q w t) atTop
      (𝓝 (tricomi p 0 1)) := by
    apply tendsto_integral_filter_of_dominated_convergence (tricomiDensity p q 1)
    · exact Eventually.of_forall fun w =>
        (show Measurable (scaledDensity p q w) by
          unfold scaledDensity; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hw' : 0 < w := by linarith
      have h : w⁻¹ * t ≤ t := mul_le_of_le_one_left ht'.le (inv_le_one_of_one_le₀ hw)
      unfold scaledDensity tricomiDensity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), neg_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hq) (by positivity)) (by positivity)
    · exact tricomi_integrable hp hq zero_lt_one
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have he : Tendsto (fun w : ℝ => 1 + w⁻¹ * t) atTop (𝓝 1) := by
        simpa using (tendsto_inv_atTop_zero.mul_const t).const_add 1
      unfold scaledDensity tricomiDensity
      simpa using ((he.rpow_const (p := q) (Or.inl one_ne_zero)).const_mul
        (t ^ (p - 1))).mul_const (exp (-t))
  exact hy.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
                      exact (scaled_density hx p q).symm)

theorem tricomi_scale_next (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (fun w => w ^ p * tricomi (p + 1) q w) atTop (𝓝 0) := by
  refine ((tricomi_scale (p := p + 1) (by linarith) hq).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp
  rw [Real.rpow_add_one hx.ne']
  field_simp

end Zitter.MassScale
