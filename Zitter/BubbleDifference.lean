/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleAngular

/-!
# Why the polarization loop needs two subtractions

Use squared masses d, d+U and d+2U with coefficients 1,-2,1.
The resulting second difference is absolutely integrable. A single
subtraction would leave a nonzero longitudinal surface term.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex MeasureTheory Real Set Filter Topology

variable {d U : ℝ}

/-- The mass-squared Pauli-Villars prescription for the electron loop. -/
def twice (f : ℝ → ℝ) (d U : ℝ) :=
  f d - 2 * f (d+U) + f (d+2*U)

theorem first_diff (hd : 0 < d) (hU : 0 ≤ U) :
    twice (fun x => 1/x) d U = 2*U^2 / (d*(d+U)*(d+2*U)) := by
  unfold twice
  field_simp
  ring

private theorem second_diff (hd : 0 < d) (hU : 0 ≤ U) :
    twice (fun x => 1/x^2) d U = 2*U^2 * (3*(d+U)^2-U^2) /
      (d^2*(d+U)^2*(d+2*U)^2) := by
  unfold twice
  field_simp
  ring

private theorem first_bound (hd : 0 < d) (hU : 0 ≤ U) :
    |twice (fun x => 1/x) d U| ≤ 2*U^2 / d^3 := by
  rw [first_diff hd hU, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_succ, sq]
  gcongr <;> linarith

private theorem second_bound (hd : 0 < d) (hU : 0 ≤ U) :
    |twice (fun x => 1/x^2) d U| ≤ 6*U^2 / d^4 := by
  have e : 0 ≤ 3*(d+U)^2-U^2 := by nlinarith
  rw [second_diff hd hU, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2*U^2 * (3*(d+U)^2) / (d^2*(d+U)^2*(d+2*U)^2) := by
      gcongr
      exact sub_le_self _ (sq_nonneg _)
    _ = 6*U^2 / (d^2*(d+2*U)^2) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show d^4 = d^2*d^2 by ring]
      gcongr
      linarith

/-- After the two cancellations, even a numerator of order d in
a denominator d² leaves a bound proportional to d⁻³. -/
theorem difference_bound (hd : 0 < d) (hU : 0 ≤ U) (a b K : ℝ) (hb : |b| ≤ K * d) :
    |twice (fun x => a/x + b/x^2) d U| ≤ (2*|a| + 6*K)*U^2 / d^3 := by
  have e : twice (fun x => a/x + b/x^2) d U = a * twice (fun x => 1/x) d U +
      b * twice (fun x => 1/x^2) d U := by unfold twice; ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have v := mul_le_mul_of_nonneg_left (first_bound hd hU) (abs_nonneg a)
  have w := mul_le_mul hb (second_bound hd hU) (abs_nonneg _) ((abs_nonneg _).trans hb)
  apply (add_le_add v w).trans_eq
  field_simp

private theorem surface_asymptotic (hd : 0 < d) :
    Tendsto (fun R => surface R d - 2*π^2*(R^2-d)) atTop (𝓝 0) := by
  have t : Tendsto (fun R : ℝ => R^2+d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by decide))
  apply ((tendsto_const_nhds (x := 2*π^2*d^2)).div_atTop t).congr'
  apply Eventually.of_forall
  intro R
  unfold surface
  field_simp
  ring

/-- The surface contribution from a single subtracting fermion survives. -/
theorem single_surface (hd : 0 < d) (hU : 0 ≤ U) :
    Tendsto (fun R => surface R d - surface R (d+U)) atTop (𝓝 (2*π^2*U)) := by
  have h := ((surface_asymptotic hd).sub
    (surface_asymptotic (add_pos_of_pos_of_nonneg hd hU))).add_const (2*π^2*U)
  rw [sub_zero, zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

/-- The two-subtraction prescription removes the entire longitudinal term. -/
theorem double_surface (hd : 0 < d) (hU : 0 ≤ U) :
    Tendsto (fun R => twice (surface R) d U) atTop (𝓝 0) := by
  have h := (single_surface hd hU).sub (single_surface (add_pos_of_pos_of_nonneg hd hU) hU)
  rw [sub_self] at h
  apply h.congr'
  apply Eventually.of_forall
  intro R
  dsimp only [twice]
  rw [show d+U+U = d+2*U by ring]
  ring

private theorem log_asymptotic (hd : 0 < d) :
    Tendsto (fun R => logBlock R d - π^2*(log (R^2)-1)) atTop (𝓝 (-π^2 * log d)) := by
  have r : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
  have s := tendsto_atTop_add_const_right _ d r
  have u := tendsto_const_nhds (x := d) (f := (atTop : Filter ℝ))
  have t := ((((u.div_atTop r).const_add 1).log (by norm_num)).add
    (u.div_atTop s)).sub_const (log d) |>.const_mul (π^2)
  simp only [add_zero, log_one, zero_sub, mul_neg, ← neg_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [logBlock]
  rw [show 1+d/R^2 = (R^2+d)/R^2 by field_simp, log_div (by positivity) (by positivity)]
  field_simp
  ring

/-- The finite remainder after the two ultraviolet subtractions. -/
theorem double_log (hd : 0 < d) (hU : 0 ≤ U) :
    Tendsto (fun R => twice (logBlock R) d U) atTop (𝓝 (-π^2 * twice log d U)) := by
  have e := ((log_asymptotic hd).sub
    ((log_asymptotic (add_pos_of_pos_of_nonneg hd hU)).const_mul 2)).add
      (log_asymptotic (add_pos_of_pos_of_nonneg hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hU)))
  rw [show -π^2 * twice log d U = -π^2 * log d - 2 * (-π^2 * log (d+U)) +
    (-π^2 * log (d+2*U)) by unfold twice; ring]
  exact e.congr' (Eventually.of_forall fun _ => by dsimp only [twice]; ring)

end Zitter.Polarization
