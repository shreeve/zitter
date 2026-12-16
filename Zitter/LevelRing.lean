/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundRingSpectrum

/-!
# Horizontal circles and their null tangents

The vertical displacement, radius, phase and rotation rate
are independent. The parameter is coordinate time. A circle
with ρ ω = 1 has a lightlike tangent, irrespective of the
current associated with any wave.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

variable {ρ h φ : ℝ}

/-- Horizontal circle at height h. Use a positive radius and
angular rate when interpreting the motion. -/
def levelRing (ρ h ω φ t : ℝ) : Spacetime :=
  ![t,ρ*cos (ω*t+φ),ρ*sin (ω*t+φ),h]

theorem levelRing_zero (ρ h ω : ℝ) : levelRing ρ h ω 0 0 = ![0,ρ,0,h] := by
  simp [levelRing]

theorem levelRing_quarter (ρ h ω : ℝ) : levelRing ρ h ω (π/2) 0 = ![0,0,ρ,h] := by
  simp [levelRing]

theorem levelRing_zitter (ω : ℝ) : levelRing (1/ω) 0 ω 0 = zitterPos ω := by
  funext t
  simp only [levelRing,zitterPos,add_zero,mul_one,div_eq_inv_mul]

theorem levelRing_den (ρ h ω φ t : ℝ) :
    lossDen (levelRing ρ h ω φ t) = 1 + ρ^2 + h^2 := by
  simp [lossDen,levelRing]
  linear_combination ρ^2 * sin_sq_add_cos_sq (ω*t+φ)

theorem levelRing_deriv (e : ρ * ω = 1) (h φ t : ℝ) :
    HasDerivAt (levelRing ρ h ω φ) (zitterVel 1 (ω*t+φ)) t := by
  rw [hasDerivAt_pi]
  intro i
  have d : HasDerivAt (fun s => ω*s+φ) ω t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).add_const φ
  fin_cases i
  · exact hasDerivAt_id' t
  · convert d.cos.const_mul ρ using 1
    · rfl
    simp [zitterVel]
    linear_combination -sin (ω*t+φ) * e
  · convert d.sin.const_mul ρ using 1
    · rfl
    simp [zitterVel]
    linear_combination -cos (ω*t+φ) * e
  · exact hasDerivAt_const t (h : ℝ)

end Zitter.SelfField
