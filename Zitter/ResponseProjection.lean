/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FourthOrder

/-!
# Projecting the first variation of the moment

The polar variable is t = cos θ. For the dipole weight 1−t² the mean
of t² is 1/5. Both upper and lower spin slots matter. The degree-three
part of the magnetic variation drops out without setting it to zero.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

/-- Exact weighted average, including the normalization of the dipole.
The argument of the affine function is t². -/
theorem dipole_average (u : ℝ → ℝ)
    (affine : ∀ x, u x = u 0 + x * (u 1 - u 0)) :
    (∫ t in (-1:ℝ)..1, (1 - t ^ 2) * u (t ^ 2)) / 2 = 2 / 3 * u (1 / 5) := by
  have e : (fun t : ℝ => (1 - t ^ 2) * u (t ^ 2)) =
      fun t => u 0 + (u 1 - 2 * u 0) * t ^ 2 + (u 0 - u 1) * t ^ 4 := by
    funext t
    rw [affine (t ^ 2)]
    ring
  rw [e, intervalIntegral.integral_add
      (by exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (by exact (by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, affine (1 / 5)]
  norm_num
  ring

/-- First variation of the radial normalization integrand. -/
def normRate (r : ℝ) (s : RadialResponse) : ℝ :=
  2 * r ^ 2 * s.f * s.F + s.z ^ 2 / 4

/-- Angular integral of the variation of ρ(pj−dA)−v², with ρ the
cylindrical radius. The radial measure factor r² is included. -/
def magneticRate (r : ℝ) (s : RadialResponse) : ℝ :=
  2 * r ^ 2 / 3 * ((s.P - s.D / 5) * s.f * s.z + s.p * s.dipole +
    s.b * s.f * (s.F - s.L / 5) - s.f ^ 2 * s.B) + s.b * s.z ^ 2 / 12 -
    s.z * s.transverse / 3

/-- Angular integral of the squared lower spin-down response. -/
def mixing (r : ℝ) (s : RadialResponse) : ℝ := 2 * r ^ 2 * s.h ^ 2 / 15

/-- Before polar averaging. x is cos² θ and B₃ multiplies sin θ P₃'.
The factors V and J are 2r times the upper-slot variation and r times
the azimuthal current variation, respectively, divided by sin θ. -/
def unprojected (r : ℝ) (s : RadialResponse) (B₃ x : ℝ) : ℝ :=
  let d := (3 * x - 1) / 2
  let V := s.G + s.K * d - 3 * s.L * x - s.k * x - s.h * (1 - 2 * x) -
    s.b * s.f / 2 + (1 - 2 * s.p) * s.z / 4
  let J := s.z * (s.F + s.L * d) + s.f * V - s.z * s.h * x
  r ^ 2 * ((s.P + s.D * d) * s.f * s.z + s.p * J -
    s.f ^ 2 * (s.B + B₃ * (15 * x - 3) / 2)) +
    s.b * (2 * r ^ 2 * s.f * (s.F + s.L * d) + s.z ^ 2 / 4) / 2 -
    s.z * V / 2

/-- All three projections. The degree-two normalization variation has
zero mean. No choice of magnetic octupole B₃ affects this coefficient. -/
theorem moment_projection (r : ℝ) (s : RadialResponse) (B₃ : ℝ) :
    (∫ t in (-1:ℝ)..1, 2 * r ^ 2 * s.f * (s.F + s.L * ((3 * t ^ 2 - 1) / 2)) +
      s.z ^ 2 / 4) / 2 = normRate r s ∧
    (∫ t in (-1:ℝ)..1, (1 - t ^ 2) * unprojected r s B₃ (t ^ 2)) / 2 = magneticRate r s ∧
    (∫ t in (-1:ℝ)..1, (1 - t ^ 2) * (r ^ 2 * s.h ^ 2 * t ^ 2)) / 2 = mixing r s := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun t : ℝ => 2 * r ^ 2 * s.f * (s.F + s.L * ((3 * t ^ 2 - 1) / 2)) +
        s.z ^ 2 / 4) = fun t => 2 * r ^ 2 * s.f * (s.F - s.L / 2) + s.z ^ 2 / 4 +
        (3 * r ^ 2 * s.f * s.L) * t ^ 2 := by funext t; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
        (by exact (by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num [normRate]
    ring
  · rw [dipole_average (unprojected r s B₃)]
    · unfold unprojected magneticRate dipole transverse
      ring
    · intro x
      unfold unprojected
      ring
  · rw [dipole_average (fun x => r ^ 2 * s.h ^ 2 * x)]
    · unfold mixing
      ring
    · intro x
      ring

/-- Exact numerator at order τ², with τ = ε². -/
theorem raw_split (r : ℝ) (s : RadialResponse) :
    raw r s = (1 / 8 * (r ^ 2 * s.f ^ 2) + 1 / 2 * normRate r s + magneticRate r s) -
      mixing r s := by
  unfold raw normRate magneticRate mixing
  ring


/-- The projected integrals combine with the coefficients 1/8 and 1/2
from differentiating 1/(1+√(1−τ)). -/
theorem projected_integral
    (hN : IntegrableOn (fun r => r ^ 2 * (s r).f ^ 2) (Ioi (0 : ℝ)))
    (hn : IntegrableOn (fun r => normRate r (s r)) (Ioi (0 : ℝ)))
    (hx : IntegrableOn (fun r => magneticRate r (s r)) (Ioi (0 : ℝ)))
    (hh : IntegrableOn (fun r => mixing r (s r)) (Ioi (0 : ℝ))) :
    IntegrableOn (fun r => raw r (s r)) (Ioi (0 : ℝ)) ∧
    (∫ r in Ioi (0:ℝ), raw r (s r)) = 1 / 8 * seedNorm s +
      1 / 2 * (∫ r in Ioi (0:ℝ), normRate r (s r)) + (∫ r in Ioi (0:ℝ), magneticRate r (s r)) -
      (∫ r in Ioi (0:ℝ), mixing r (s r)) := by
  have h := (hN.const_mul (1 / 8)).add (hn.const_mul (1 / 2))
  simp only [raw_split]
  refine ⟨(h.add hx).sub hh, ?_⟩
  erw [integral_sub (h.add hx) hh, integral_add h hx,
    integral_add (hN.const_mul (1 / 8)) (hn.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul]
  rfl

end RadialResponse
end Zitter.SelfField
