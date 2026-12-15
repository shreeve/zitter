/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundMassInterval

/-!
# Local alignment of a circular pattern and the current

This calculation uses only the local direction of the current.
It is independent of the choice of polynomial pair, the sign of
the field, and the mass. The squared cosine at a null point is
exactly the reciprocal of one plus the squared chart radius.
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

theorem hopf_point_rate
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    currentRate (ψ x) = basis 0 + hopfSpeed (ψ x) x • hopfUnit x := by
  obtain ⟨σ,z,c,_,_,_,d⟩ := hopf_line_rate eq hψ zero charge pos
  have h := (d 0 (x 0)).2
  simp only [sub_self,zero_smul,add_zero,c] at h
  rw [hopf_rate_reading pos.ne' h,h]

theorem hopf_point_light
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    NullAt ψ x ↔ hopfSpeed (ψ x) x ^ 2 = 1 := by
  rw [NullAt,and_iff_right pos,hopf_rate_null_iff pos.ne' (hopf_point_rate eq hψ zero charge pos)]

theorem levelRing_dot (ρ h ω φ r b : ℝ) :
    (∑ i : Fin 3, (basis 0 + b • hopfUnit (levelRing ρ h ω φ r)) i.succ *
      zitterVel 1 (ω*r+φ) i.succ) = b * (2*ρ/(1+ρ^2+h^2)) := by
  have a : 0 < 1+ρ^2+h^2 := by positivity
  rw [Fin.sum_univ_three]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hopfUnit,levelRing_den]
  simp [levelRing,lossAxis,zitterVel,basis]
  field_simp
  linear_combination b*ρ * sin_sq_add_cos_sq (ω*r+φ)

theorem levelRing_light_angle (hr : 0 < ρ)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (spot : NullAt ψ (levelRing ρ h ω φ r)) :
    (∑ i : Fin 3, currentRate (ψ (levelRing ρ h ω φ r)) i.succ *
      zitterVel 1 (ω*r+φ) i.succ) ^ 2 = (‖levelRatio ρ h φ‖^2 + 1)⁻¹ := by
  have b := (hopf_point_light eq hψ zero charge spot.1).mp spot
  rw [hopf_point_rate eq hψ zero charge spot.1,levelRing_dot,mul_pow,b,one_mul,
    levelRatio_square hr, ← inv_pow,inv_div]

end Zitter.SelfField
