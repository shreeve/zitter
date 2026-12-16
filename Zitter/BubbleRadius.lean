/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleTrace
import Zitter.EuclideanRadius

/-!
# The two divergent radial integrals at a finite radius

A single hard cutoff gives a longitudinal surface term. Keeping this
term explicitly makes it possible to test the regulator.
-/

noncomputable section
namespace Zitter.Polarization
open MeasureTheory Vertex Metric Real

variable {d R : ℝ}

def surface (R d : ℝ) := 2*π^2 * R^4 / (R^2+d)

def logBlock (R d : ℝ) := π^2 * (log (R^2+d) - log d - R^2/(R^2+d))

theorem radial_surface (hd : 0 < d) (hR : 0 ≤ R) :
    (∫ l in ball (0 : FourSpace) R, 1/(‖l‖^2+d)^2 * (4*d + 2*‖l‖^2)) =
      surface R d := by
  rw [radial_four hR (fun t => 1/(t^2+d)^2 * (4*d + 2*t^2))]
  have a (t : ℝ) : HasDerivAt (fun u : ℝ => u^4/(u^2+d))
      (t^3 * (1/(t^2+d)^2 * (4*d + 2*t^2))) t := by
    apply (((hasDerivAt_id' t).fun_pow 4).div
      (((hasDerivAt_id' t).fun_pow 2).add_const d) (by positivity)).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have c : Continuous (fun t : ℝ => t^3 * (1/(t^2+d)^2 * (4*d + 2*t^2))) := by
    fun_prop (disch := intro; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a t)
    (c.intervalIntegrable _ _), surface, zero_pow (by decide : 4 ≠ 0), zero_div, sub_zero,
    mul_div_assoc]

theorem radial_log (hd : 0 < d) (hR : 0 ≤ R) :
    (∫ l in ball (0 : FourSpace) R, 1/(‖l‖^2+d)^2) = logBlock R d := by
  rw [radial_four hR (fun t => 1/(t^2+d)^2)]
  have a (t : ℝ) : HasDerivAt (fun u : ℝ => (log (u^2+d) - u^2/(u^2+d))/2)
      (t^3 * (1/(t^2+d)^2)) t := by
    have b := (hasDerivAt_id' t).fun_pow 2
    have j := b.add_const d
    apply (((j.log (by positivity)).sub (b.div j (by positivity))).div_const 2).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have c : Continuous (fun t : ℝ => t^3 * (1/(t^2+d)^2)) := by
    fun_prop (disch := intro; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a t)
    (c.intervalIntegrable _ _), logBlock, zero_pow (by decide : 2 ≠ 0), zero_add, zero_div,
    sub_zero]
  ring

/-- The unwanted contribution is already present at positive cutoff. -/
theorem surface_nonzero (hd : 0 < d) (hR : 0 < R) : 0 < surface R d := by
  unfold surface
  positivity

end Zitter.Polarization
