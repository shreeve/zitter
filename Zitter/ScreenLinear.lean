/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLeading
import Zitter.KummerTransform

/-!
# Exact finite infrared solution for the saturated linear kernel

Use reduction of order on the positive integrated mode. This yields a
regular second solution directly from a real integral. The infrared
endpoint r is fixed and w runs from the trial ultraviolet boundary to r.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Primitive for reduction of order. The values below 4.5 are unused.
The constant extension of the denominator makes the integrand continuous. -/
def linearPrimitive (w : ℝ) :=
  ∫ u in (4.5 : ℝ)..w, exp u / criticalMoment (max 4.5 u) ^ 2

/-- Moment of the linear solution satisfying the finite infrared condition. -/
def linearMoment (r w : ℝ) :=
  criticalMoment w * (linearPrimitive r - linearPrimitive w)

/-- Mass of this solution, in a positive normalization at r. -/
def linearMass (r w : ℝ) :=
  criticalMass w * (linearPrimitive r - linearPrimitive w) + exp w / criticalMoment w

/-- Bare source of this linear solution at a trial cutoff w. -/
def linearSource (r w : ℝ) := linearMass r w - 2.25 / w * linearMoment r w

variable {r w d : ℝ}

theorem primitive_deriv (hw : 4.5 ≤ w) :
    HasDerivAt linearPrimitive (exp w / criticalMoment w ^ 2) w := by
  have h (x : ℝ) : 0 < max 4.5 x := by linarith [le_max_left (4.5 : ℝ) x]
  have ha : Continuous (fun x : ℝ => criticalMoment (max 4.5 x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (critical_moment_deriv (h x)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun y : ℝ => max 4.5 y) x)
  have hc : Continuous (fun x : ℝ => exp x / criticalMoment (max 4.5 x) ^ 2) :=
    continuous_exp.div (ha.pow 2) fun _ =>
      (sq_pos_of_pos (critical_moment_pos (le_max_left _ _))).ne'
  have hv := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 4.5 w) (hc.stronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt
  rw [max_eq_right hw] at hv
  exact hv

theorem primitive_order : StrictMonoOn linearPrimitive (Ici 4.5) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun w =>
    exp w / criticalMoment w ^ 2) (convex_Ici _)
  · exact fun w hw => (primitive_deriv hw).continuousAt.continuousWithinAt
  · exact fun w hw => (primitive_deriv (interior_subset hw)).hasDerivWithinAt
  · exact fun w hw => div_pos (exp_pos _) (sq_pos_of_pos
      (critical_moment_pos (interior_subset hw)))

theorem linear_mass_pos (hw : 4.5 ≤ w) (hr : w ≤ r) : 0 < linearMass r w := by
  have he := primitive_order.monotoneOn hw (hw.trans hr) hr
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (critical_mass_pos hw).le (sub_nonneg.mpr he))
    (div_pos (exp_pos w) (critical_moment_pos hw))

theorem linear_moment_deriv (hw : 4.5 ≤ w) :
    HasDerivAt (linearMoment r) (linearMoment r w - linearMass r w) w := by
  have hp : 0 < w := by linarith
  have ha := critical_moment_pos hw
  refine ((critical_moment_deriv hp).fun_mul
    ((primitive_deriv hw).const_sub (linearPrimitive r))).congr_deriv ?_
  unfold linearMoment linearMass
  field_simp
  ring

theorem linear_mass_deriv (hw : 4.5 ≤ w) :
    HasDerivAt (linearMass r) (kondoSlope 2.25 (linearMoment r) w) w := by
  have hp : 0 < w := by linarith
  have ha := critical_moment_pos hw
  refine (((critical_mass_deriv hp).fun_mul ((primitive_deriv hw).const_sub
    (linearPrimitive r))).add ((hasDerivAt_exp w).fun_div (critical_moment_deriv hp)
    ha.ne')).congr_deriv ?_
  unfold kondoSlope linearMoment
  field_simp
  ring

/-- Direct substitution in the original differential equation. -/
theorem linear_kondo (r : ℝ) (hw : 4.5 ≤ w) :
    let D := kondoSlope 2.25 (linearMoment r)
    HasDerivAt (linearMass r) (D w) w ∧
    HasDerivAt D ((w / (w - 1) - 2 / w) * D w - 2.25 * (1 / w - 1 / w ^ 2) * linearMass r w) w := by
  have hp : 0 < w := by linarith
  have he : w - 1 ≠ 0 := by linarith
  refine ⟨linear_mass_deriv hw, ?_⟩
  have hx := hasDerivAt_id' w
  refine ((((hx.sub_const 1).const_mul 2.25).fun_mul (linear_moment_deriv (r := r) hw)).fun_div
    (hx.fun_pow 2) (sq_pos_of_pos hp).ne').congr_deriv ?_
  unfold kondoSlope
  field_simp
  ring

theorem linear_ir (hr : 4.5 ≤ r) :
    linearMoment r r = 0 ∧ HasDerivAt (linearMass r) 0 r := by
  have he : linearMoment r r = 0 := by simp [linearMoment]
  refine ⟨he, (linear_mass_deriv hr).congr_deriv ?_⟩
  simp [kondoSlope, he]

theorem linear_source_deriv (hw : 4.5 ≤ w) :
    HasDerivAt (linearSource r) (2.25 / w * linearMass r w) w := by
  have hp : 0 < w := by linarith
  have hd := (hasDerivAt_const w (2.25 : ℝ)).fun_div (hasDerivAt_id' w) hp.ne'
  refine ((linear_mass_deriv hw).sub (hd.fun_mul (linear_moment_deriv hw))).congr_deriv ?_
  unfold kondoSlope
  field_simp
  ring

theorem linear_source_order (r : ℝ) : StrictMonoOn (linearSource r) (Icc 4.5 r) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun w => 2.25 / w * linearMass r w) (convex_Icc _ _)
  · exact fun w hw => (linear_source_deriv hw.1).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun w hw => (linear_source_deriv hw.1.le).hasDerivWithinAt
  · rw [interior_Icc]
    intro w hw
    have hp : 0 < w := by linarith [hw.1]
    exact mul_pos (by positivity) (linear_mass_pos hw.1.le hw.2.le)

end Zitter.MassScale
