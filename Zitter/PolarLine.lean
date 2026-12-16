/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Minkowski

/-!
# A smooth longitudinal profile for an aligned Dirac column

Let b > 0 round the cusp in exp(−2m|z|). A half-angle makes
the upper and lower amplitudes solve the longitudinal Dirac
equations in an explicit scalar potential. This potential is
prescribed. No Maxwell source assumption is made.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {b m : ℝ}

private def halfAngle (b z : ℝ) := -arctan (z/b) / 2

/-- Upper real amplitude of the polarized channel. -/
def polarUpper (m b z : ℝ) : ℝ := exp (-m * √(b^2 + z^2)) * cos (halfAngle b z)

/-- The lower amplitude is i times this real function. -/
def polarLower (m b z : ℝ) : ℝ := exp (-m * √(b^2 + z^2)) * sin (halfAngle b z)

/-- Scalar potential for unit coupling. -/
def polarVoltage (m b z : ℝ) : ℝ :=
  -(1 / (1 + (z/b)^2) * (1/b)) / 2 - m * cos (2 * halfAngle b z)

theorem polar_line_examples :
    polarUpper 1 1 0 = exp (-1) ∧ polarLower 1 1 0 = 0 ∧
      polarVoltage 1 1 0 = -3/2 ∧ polarVoltage 0 1 0 = -1/2 := by
  norm_num [polarUpper, polarLower, polarVoltage, halfAngle]

theorem polar_line_density (m b z : ℝ) :
    polarUpper m b z ^ 2 + polarLower m b z ^ 2 = exp (-2*m * √(b^2 + z^2)) := by
  have h : -2*m * √(b^2 + z^2) = -m * √(b^2 + z^2) + -m * √(b^2 + z^2) := by ring
  rw [h, exp_add, polarUpper, polarLower, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq]
  ring

theorem polar_line_smooth (m : ℝ) (hb : 0 < b) :
    ContDiff ℝ 2 (polarUpper m b) ∧ ContDiff ℝ 2 (polarLower m b) ∧
      ContDiff ℝ 2 (polarVoltage m b) := by
  have h : ContDiff ℝ 2 (halfAngle b) :=
    (Real.contDiff_arctan.comp (contDiff_id.div_const b)).neg.div_const 2
  have r : ContDiff ℝ 2 (fun z : ℝ => √(b^2 + z^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun z => by dsimp; positivity)
  have d : ContDiff ℝ 2 (fun z : ℝ => exp (-m * √(b^2 + z^2))) :=
    (contDiff_const.mul r).exp
  refine ⟨d.mul h.cos, d.mul h.sin, ?_⟩
  unfold polarVoltage
  fun_prop (disch := intro z; positivity)

private theorem polar_sine (hb : 0 < b) (z : ℝ) :
    sin (2 * halfAngle b z) = -z / √(b^2 + z^2) := by
  rw [halfAngle, mul_div_cancel₀ _ two_ne_zero, sin_neg, sin_arctan,
    show 1 + (z/b)^2 = (b^2 + z^2) / b^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hb.le]
  field_simp

/-- The signed overlap is nonzero on both sides of the central plane. -/
theorem polar_line_overlap (m : ℝ) (hb : 0 < b) (z : ℝ) :
    2 * polarUpper m b z * polarLower m b z =
      -z / √(b^2 + z^2) * exp (-2*m * √(b^2 + z^2)) := by
  rw [← polar_sine hb, sin_two_mul, ← polar_line_density, polarUpper, polarLower]
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq]
  ring

theorem polar_line_deriv (m : ℝ) (hb : 0 < b) (z : ℝ) :
    HasDerivAt (polarUpper m b) ((m - polarVoltage m b z) * polarLower m b z) z ∧
    HasDerivAt (polarLower m b) ((m + polarVoltage m b z) * polarUpper m b z) z := by
  have dz := hasDerivAt_id' z
  have h : HasDerivAt (halfAngle b) (-(1 / (1 + (z/b)^2) * (1/b)) / 2) z :=
    (dz.div_const b).arctan.neg.div_const 2
  let A (t : ℝ) := exp (-m * √(b^2 + t^2))
  have d : HasDerivAt A (A z * (m * sin (2 * halfAngle b z))) z := by
    have g := ((dz.pow 2).const_add (b^2)).sqrt (by dsimp; positivity)
    convert (g.const_mul (-m)).exp using 1
    rw [polar_sine hb]
    simp only [Pi.pow_apply]
    unfold A
    ring
  constructor
  · convert d.mul h.cos using 1
    · rfl
    rw [polarVoltage, polarLower, sin_two_mul, cos_two_mul]
    unfold A
    ring
  convert d.mul h.sin using 1
  · rfl
  rw [polarVoltage, polarUpper, sin_two_mul, cos_two_mul_eq_one_sub]
  unfold A
  ring

/-- In closed form this is the static potential of Campos, Cabrera,
Rabitz and Bondar, Phys. Rev. Lett. 119, 173203 (2017), Eq. (12),
in units ℏ = c = 1, with unit coupling and b = ξ. -/
theorem polar_voltage_explicit (m : ℝ) (hb : 0 < b) (z : ℝ) :
    polarVoltage m b z = -(b*m) / √(b^2 + z^2) - b / (2 * (b^2 + z^2)) := by
  rw [polarVoltage, halfAngle, mul_div_cancel₀ _ two_ne_zero, cos_neg, cos_arctan,
    show 1 + (z/b)^2 = (b^2 + z^2) / b^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hb.le]
  field_simp
  ring

end Zitter.SelfField
