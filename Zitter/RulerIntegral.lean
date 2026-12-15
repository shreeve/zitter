/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AbsoluteRuler

/-!
# The Dirichlet integral of the radial charge weight

The dimensionless integral in three dimensions reduces to
∫₀^∞ u⁴/(1+u²)⁴ du = π/32. Use a recurrence and the arctangent
integral, without assuming the value of any special function.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

private def h (x : ℝ) := (1+x^2)⁻¹

private theorem h_range (x : ℝ) : 0 < h x ∧ h x ≤ 1 :=
  ⟨by unfold h; positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))⟩

private theorem moment_int (n : ℕ) : Integrable (fun x => h x ^ (n+1)) := by
  have d : Continuous h := (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun x => (show 0 < 1+x^2 by positivity).ne')
  apply integrable_inv_one_add_sq.mono' (d.pow _).aestronglyMeasurable
  filter_upwards with x
  obtain ⟨p, b⟩ := h_range x
  change ‖h x ^ (n+1)‖ ≤ h x
  rw [Real.norm_of_nonneg (pow_nonneg p.le _), pow_succ]
  exact mul_le_of_le_one_left p.le (pow_le_one₀ p.le b)

private theorem moment_end (n : ℕ) :
    Tendsto (fun x => x * h x ^ (n+1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx.le (pow_nonneg (h_range _).1.le _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  obtain ⟨p, b⟩ := h_range x
  rw [pow_succ, mul_comm (h x ^ n), ← mul_assoc]
  apply (mul_le_of_le_one_right (mul_nonneg hx.le p.le) (pow_le_one₀ p.le b)).trans
  unfold h
  field_simp
  linarith

private theorem moment_rule (n : ℕ) :
    2*((n:ℝ)+1) * (∫ x in Ioi (0:ℝ), h x ^ (n+2)) =
      (2*(n:ℝ)+1) * (∫ x in Ioi (0:ℝ), h x ^ (n+1)) := by
  let f (x) := 2*((n:ℝ)+1) * h x ^ (n+2) - (2*(n:ℝ)+1) * h x ^ (n+1)
  have der (x : ℝ) (_ : x ∈ Ici 0) :
      HasDerivAt (fun x => x * h x ^ (n+1)) (f x) x := by
    have dh : HasDerivAt h (-2*x * h x ^ 2) x := by
      have d := (((hasDerivAt_id' x).pow 2).const_add 1).inv
        (show 1 + x^2 ≠ 0 by positivity)
      convert d using 1
      · rfl
      · simp [h, div_eq_mul_inv]
    have k := (hasDerivAt_id' x).mul (dh.pow (n+1))
    convert k using 1
    have j : (1+x^2) * h x = 1 := mul_inv_cancel₀ (by positivity)
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ (h x) n,
      pow_succ (h x) (n+1), one_mul]
    linear_combination 2*((n:ℝ)+1) * h x ^ (n+1) * j
  have i := ((moment_int (n+1)).const_mul (2*((n:ℝ)+1))).integrableOn (s := Ioi 0)
  have j := ((moment_int n).const_mul (2*(n:ℝ)+1)).integrableOn (s := Ioi 0)
  have k := integral_Ioi_of_hasDerivAt_of_tendsto' der (i.sub j) (moment_end n)
  unfold f at k
  rw [integral_sub i j, integral_const_mul,
    integral_const_mul, zero_mul, sub_zero, sub_eq_zero] at k
  exact k

theorem ruler_radial_integral :
    (∫ x in Ioi (0:ℝ), x^4 / (1+x^2)^4) = π/32 := by
  have e (x : ℝ) : x^4 / (1+x^2)^4 = h x ^ 2 - 2 * h x ^ 3 + h x ^ 4 := by
    unfold h
    field_simp
    ring
  have i := (moment_int 1).integrableOn (s := Ioi 0)
  have j := ((moment_int 2).const_mul 2).integrableOn (s := Ioi 0)
  have k := (moment_int 3).integrableOn (s := Ioi 0)
  simp_rw [e]
  have ij : IntegrableOn (fun x => h x ^ 2 - 2 * h x ^ 3) (Ioi 0) := i.sub j
  rw [integral_add ij k, integral_sub i j, integral_const_mul]
  have a := moment_rule 0
  have b := moment_rule 1
  have c := moment_rule 2
  have g : (∫ x in Ioi (0:ℝ), h x) = π/2 := by simp [h]
  norm_num only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_one] at a b c
  linarith only [a, b, c, g]

private theorem rational_integral (n : ℕ) :
    (∫ x, radialWeight 1 x ^ (n+2)) = 4*π *
      ((∫ r in Ioi (0:ℝ), h r ^ (n+1)) - ∫ r in Ioi (0:ℝ), h r ^ (n+2)) := by
  have w (x : Space) : radialWeight 1 x = h (radius3 x) := by simp [radialWeight, h]
  have e (r : ℝ) : r^2 * h r ^ (n+2) = h r ^ (n+1) - h r ^ (n+2) := by
    have j : (1+r^2) * h r = 1 := mul_inv_cancel₀ (by positivity)
    rw [pow_succ (h r) (n+1)]
    linear_combination h r ^ (n+1) * j
  simp_rw [w]
  rw [radial_integral (fun r => h r ^ (n+2))]
  simp_rw [e]
  rw [integral_sub (moment_int n).integrableOn (moment_int (n+1)).integrableOn]

/-- Three exact whole-space integrals for the unit radial weight.
These normalize the Loss–Yau pair and measure the field strength. -/
theorem radial_weight_moments :
    (∫ x, radialWeight 1 x ^ 2) = π^2 ∧
    (∫ x, radialWeight 1 x ^ 3) = π^2/4 ∧
    (∫ x, radialWeight 1 x ^ 4) = π^2/8 := by
  have a := moment_rule 0
  have b := moment_rule 1
  have c := moment_rule 2
  have g : (∫ x in Ioi (0:ℝ), h x) = π/2 := by simp [h]
  norm_num only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_one] at a b c
  have p : (∫ x in Ioi (0:ℝ), h x ^ 2) = π/4 := by linarith
  have u : (∫ x in Ioi (0:ℝ), h x ^ 3) = 3*π/16 := by linarith
  have v : (∫ x in Ioi (0:ℝ), h x ^ 4) = 5*π/32 := by linarith
  rw [rational_integral 0, rational_integral 1, rational_integral 2]
  norm_num only [Nat.reduceAdd, pow_one, g, p, u, v]
  exact ⟨by ring, by ring, by ring⟩

end Zitter.SelfField
