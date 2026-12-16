/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinWindow

/-!
# A smooth transition of the chiral angle

The angle is constant outside a central interval. Its sine acts
as a rounded sign function in the axial divergence equation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {e L z a : ℝ}

/-- Positive-part powers used for the central transition and the bends. -/
theorem ramp_power_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ (n + 2)) (((n:ℝ) + 2) * max z 0 ^ (n + 1)) z := by
  have t := join_derivatives (f := fun _ => 0) (g := fun y : ℝ => y^(n + 2))
    (f' := fun _ => 0) (g' := fun y => ((n:ℝ) + 2) * y^(n + 1)) (a := 0)
    (fun y => hasDerivAt_const y 0) (fun y => by
      simpa using hasDerivAt_pow (n + 2) y) (by simp) (by simp) z
  have h (j : ℕ) (x : ℝ) : max x 0 ^ (j + 1) = if x ≤ 0 then 0 else x^(j + 1) := by
    split
    · rename_i u; simp [max_eq_right u]
    · rename_i u; rw [max_eq_left (le_of_not_ge u)]
  simp only [h, mul_ite, mul_zero]
  exact t

theorem ramp_power_smooth (n : ℕ) :
    ContDiff ℝ 1 (fun u : ℝ => max u 0 ^ (n + 2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (ramp_power_deriv n z).differentiableAt, ?_⟩
  have h : deriv (fun u : ℝ => max u 0 ^ (n + 2)) =
      fun z => ((n:ℝ) + 2) * max z 0 ^ (n + 1) := funext fun z => (ramp_power_deriv n z).deriv
  rw [h]
  fun_prop

/-- The chiral angle. Use e > 0 throughout. -/
def bendAngle (e z : ℝ) : ℝ :=
  -π / 4 * ((max (e + z) 0 ^ 4 - max (e - z) 0 ^ 4) /
    (max (e + z) 0 ^ 4 + max (e - z) 0 ^ 4))

/-- Slope of the rounded absolute value in the longitudinal profile. -/
def bendSign (e z : ℝ) : ℝ := -sin (2 * bendAngle e z)

theorem bendAngle_smooth (he : 0 < e) : ContDiff ℝ 1 (bendAngle e) := by
  have p : ContDiff ℝ 1 (fun z : ℝ => max (e + z) 0 ^ 4) :=
    (ramp_power_smooth 2).comp (contDiff_const.add contDiff_id)
  have q : ContDiff ℝ 1 (fun z : ℝ => max (e - z) 0 ^ 4) :=
    (ramp_power_smooth 2).comp (contDiff_const.sub contDiff_id)
  apply contDiff_const.mul ((p.sub q).div (p.add q) _)
  intro z
  change max (e + z) 0 ^ 4 + max (e - z) 0 ^ 4 ≠ 0
  rcases le_total 0 z with hz|hz
  · have : 0 < max (e + z) 0 := lt_max_of_lt_left (by linarith)
    positivity
  have : 0 < max (e - z) 0 := lt_max_of_lt_left (by linarith)
  positivity

theorem bendAngle_odd (e z : ℝ) : bendAngle e (-z) = -bendAngle e z := by
  simp only [bendAngle, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (max (e - z) 0 ^ 4),
    ← neg_sub (max (e + z) 0 ^ 4) (max (e - z) 0 ^ 4), neg_div, mul_neg]

theorem bendAngle_right (he : 0 < e) (hz : e ≤ z) : bendAngle e z = -π / 4 := by
  have p : 0 < e + z := by linarith
  rw [bendAngle, max_eq_right (sub_nonpos.mpr hz), max_eq_left p.le]
  norm_num [p.ne']

theorem bendAngle_flat (he : 0 < e) (hz : e < |z|) : deriv (bendAngle e) z = 0 := by
  rcases lt_abs.mp hz with h | h
  · have t : bendAngle e =ᶠ[𝓝 z] fun _ => -π / 4 := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact bendAngle_right he (le_of_lt hy)
    rw [t.deriv_eq, deriv_const]
  have p : z < -e := by linarith
  have t : bendAngle e =ᶠ[𝓝 z] fun _ => -(-π / 4) := by
    filter_upwards [gt_mem_nhds p] with y hy
    rw [← neg_neg y, bendAngle_odd, bendAngle_right he (by linarith : e ≤ -y)]
  rw [t.deriv_eq, deriv_const]

theorem bendSign_odd (e z : ℝ) : bendSign e (-z) = -bendSign e z := by
  simp [bendSign, bendAngle_odd]

theorem bendSign_right (he : 0 < e) (hz : e ≤ z) : bendSign e z = 1 := by
  rw [bendSign, bendAngle_right he hz, show 2 * (-π / 4) = -(π / 2) by ring,
    sin_neg, sin_pi_div_two, neg_neg]

theorem bendSign_bound (e z : ℝ) : |bendSign e z| ≤ 1 := by
  rw [bendSign, abs_neg]
  exact abs_sin_le_one _

theorem bendSign_continuous (he : 0 < e) : Continuous (bendSign e) :=
  (Real.continuous_sin.comp (continuous_const.mul (bendAngle_smooth he).continuous)).neg

theorem bendSign_examples :
    bendAngle 1 0 = 0 ∧ bendSign 1 0 = 0 ∧ bendSign 1 1 = 1 ∧ bendSign 1 (-1) = -1 := by
  have z : bendAngle 1 0 = 0 := by norm_num [bendAngle]
  exact ⟨z, by simp [bendSign, z], bendSign_right one_pos le_rfl,
    by rw [bendSign_odd, bendSign_right one_pos le_rfl]⟩

end Zitter.SelfField
