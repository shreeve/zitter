/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RadialResponse

/-!
# Removing the scalar response by an exact derivative

The independent variable in each differentiated expression is the
radial dilation t at t = 1. The flux through a sphere is r times the
displayed polynomial. Boundary conditions are needed only after
integrating in r.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

theorem unscale {a : ℝ} {u : ℝ → ℝ} (hr : 0 < r)
    (h : HasDerivAt (fun t => u (r * t)) a 1) : HasDerivAt u (a / r) r := by
  rw [← div_self hr.ne'] at h
  have d := h.comp (h := fun x => x / r) r ((hasDerivAt_id' r).div_const r)
  simpa only [Function.comp_def, mul_div_cancel₀ _ hr.ne', mul_one_div] using d

private theorem radial_derivative {a : ℝ} {u : ℝ → ℝ} (hr : 0 < r)
    (h : HasDerivAt (fun t => t * u (r * t)) a 1) :
    HasDerivAt (fun x => x * u x) a r := by
  have e := unscale (u := fun x => x * u x) (a := r * a) hr (by
    simpa only [mul_assoc] using h.const_mul r)
  rwa [mul_div_cancel_left₀ _ hr.ne'] at e

-- Differentiate the polynomial before substituting the differential equations.
scoped macro "response_diff" : tactic =>
  `(tactic|
    repeat' first
      | assumption
      | exact hasDerivAt_const _ _
      | exact hasDerivAt_id' _
      | apply HasDerivAt.fun_add
      | apply HasDerivAt.fun_sub
      | apply HasDerivAt.fun_mul
      | apply HasDerivAt.div_const
      | apply HasDerivAt.fun_neg
      | apply HasDerivAt.fun_pow)

/-- Primitive, divided by r, for the radial second-moment identity. -/
def shellFlux (r : ℝ) (s : RadialResponse) : ℝ :=
  s.b * (s.p - s.b) ^ 2 / 3 + (s.p * s.f * s.z + s.b * s.f ^ 2 / 2) / 6 -
    4 / 9 * (s.b * s.f * s.z + s.b * s.f ^ 2 / 2 - r ^ 2 * s.f ^ 4 / 4 +
      s.p * s.z ^ 2 / 2 + s.f * s.z * (3 * s.p - s.b) / 2 + s.b * s.f ^ 2 / 2 +
      r ^ 2 * s.f ^ 4 / 8 - r ^ 2 * (1 - 2 * s.p) * s.p * s.f ^ 2 / 2)

/-- Differential form of the weighted dilation and shell tests. -/
theorem shell_flux (hr : 0 < r) (eq : Follows s r) :
    HasDerivAt (fun x => x * shellFlux x (s x))
      (r ^ 2 * (s r).f ^ 2 * ((s r).b ^ 2 - 4 * (s r).b / 9 +
        (s r).p / 6 - 7 * (s r).f ^ 2 / 36) - 5 * (s r).p * (s r).z ^ 2 / 18) r := by
  apply radial_derivative (u := fun x => shellFlux x (s x)) hr
  cases eq
  unfold shellFlux
  apply HasDerivAt.congr_deriv
  · with_reducible response_diff
  simp only [rate, mul_one]
  ring

/-- Contribution of a shell dr to the numerator of the fourth coefficient.
The factor r² from volume and the angular means are already included. -/
def raw (r : ℝ) (s : RadialResponse) : ℝ :=
  r ^ 2 * s.f ^ 2 / 8 + r ^ 2 * s.f * s.F + s.z ^ 2 / 8 +
    2 * r ^ 2 / 3 * ((s.P - s.D / 5) * s.f * s.z + s.p * s.dipole +
      s.b * s.f * (s.F - s.L / 5) - s.f ^ 2 * s.B) + s.b * s.z ^ 2 / 12 -
    s.z * s.transverse / 3 - 2 * r ^ 2 * s.h ^ 2 / 15

/-- Only the degree-two lower-spinor responses L and h remain.
The sign of the coefficient of L is controlled by the seed equation. -/
def reduced (r : ℝ) (s : RadialResponse) : ℝ :=
  r ^ 2 * s.f ^ 2 * (s.b ^ 2 / 5 - s.b * s.c / 3 - 1 / 60 - s.f ^ 2 / 16) +
    (r ^ 2 * (1 - 2 * s.p) * s.f - 3 * s.z) * s.L / 5 +
    2 * r ^ 2 / 15 * ((s.b / 2 - 2 * s.c) * s.f * s.h - s.h ^ 2)

/-- Coefficients of the integrated-by-parts response, grouped by harmonic.
The actual boundary term is r times this function. -/
def flux (r : ℝ) (s : RadialResponse) : ℝ :=
  s.B * (-2 * s.b / 3 + 4 * (s.c + s.p) / 9) + s.C * (4 * s.c - 2 * s.p) / 9 +
    s.D * (-s.b / 5 + 2 * s.c / 5 + s.f ^ 2 * r ^ 2 / 15) +
    s.E * (-s.b + 2 * s.c) / 15 +
    s.F * ((4 * s.c / 9 - 8 * s.p / 9 + 2 / 3) * s.f * r ^ 2 - s.z / 2) -
    s.G * (s.f / 2 + 2 * s.z / 3) +
    2 * s.K * s.z / 15 +
    s.L * ((-4 * s.c / 45 + 8 * s.p / 45 - 2 / 15) * s.f * r ^ 2 + s.z / 5) -
    s.P * s.f ^ 2 * r ^ 2 / 3 + s.Q * (s.b - s.p) / 3 +
    s.h * ((-4 * s.c / 45 - s.p / 45 - 1 / 30) * s.f * r ^ 2 + s.z / 10) +
    s.k * s.z / 30 +
    s.b * (s.p - s.b) * (1 - (s.p - s.b)) / 15 + 11 * s.b * s.f ^ 2 / 120 +
    s.f * s.z * (s.b / 10 + 7 * s.p / 20 - 1 / 120) +
    s.z ^ 2 * (4 * s.p / 15 - 1 / 20) +
    r ^ 2 * s.f ^ 2 * (1 / 20 + s.p / 45 + s.c / 18 + 4 * s.p ^ 2 / 45 -
      s.c * s.p / 9 + 11 * s.f ^ 2 / 240)

/-- Exact elimination of the monopoles and the magnetic variation.
This checks the polynomial identity on the radial differential system,
before any boundary conditions are used. -/
theorem response_flux (hr : 0 < r) (eq : Follows s r) :
    HasDerivAt (fun x => x * flux x (s x)) (raw r (s r) - reduced r (s r)) r := by
  apply radial_derivative (u := fun x => flux x (s x)) hr
  cases eq
  unfold flux
  apply HasDerivAt.congr_deriv
  · with_reducible response_diff
  simp only [rate, raw, reduced, dipole, transverse, mul_one]
  ring

end RadialResponse
end Zitter.SelfField
