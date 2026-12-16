/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LevelAngle

/-!
# The current never follows a persistent light-speed spot

At any one contact with a unit-speed circle, tangency requires
the central circle of the Hopf chart. The accumulation test
excludes that circle for positive mass, regardless of shape.
With spherical density the squared directional cosine is 1/2.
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

theorem levelRing_step_central (hr : 0 < ρ) (e : ρ * ω = 1)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (step : CurrentStep ψ (levelRing ρ h ω φ) r) :
    ρ = 1 ∧ h = 0 := by
  have d := step.2.2.unique (levelRing_deriv e h φ r)
  have a := Q_zitterVel 1 (ω*r+φ)
  rw [← d,currentRate,QuadraticMap.map_smul,smul_eq_mul] at a
  have n := (mul_eq_zero.mp a).resolve_left (by have := step.2.1; positivity)
  have b := levelRing_light_angle hr eq hψ zero charge
    (show NullAt ψ (levelRing ρ h ω φ r) from ⟨step.2.1,n⟩)
  have k : ∑ i : Fin 3, zitterVel 1 (ω*r+φ) i.succ * zitterVel 1 (ω*r+φ) i.succ = 1 := by
    rw [Fin.sum_univ_three]
    simp [zitterVel]
    nlinarith [sin_sq_add_cos_sq (ω*r+φ)]
  rw [d,k,one_pow,eq_comm,inv_eq_one,add_eq_right] at b
  exact (levelRatio_zero hr h φ).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b))

theorem levelRing_never_tangent (hm : 0 < m) (hr : 0 < ρ) (e : ρ * ω = 1)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spots : ∃ᶠ u in 𝓝[≠] s, NullAt ψ (levelRing ρ h ω φ u)) (r : ℝ) :
    ¬CurrentStep ψ (levelRing ρ h ω φ) r := by
  have hω : 0 < ω := pos_of_mul_pos_right (e.symm ▸ zero_lt_one) hr.le
  have a := (hopf_ring_necessary hm eq hψ zero (levelRing_projection hr h ω φ)
    charge hω spots).2.1
  exact fun b => a ((levelRatio_zero hr h φ).mpr (levelRing_step_central hr e eq hψ zero charge b))

theorem round_level_angle (hm : 0 < m) (hr : 0 < ρ)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (hω : 0 < ω)
    (spots : ∃ᶠ u in 𝓝[≠] s, NullAt ψ (levelRing ρ h ω φ u)) (r : ℝ) :
    (∑ i : Fin 3, currentRate (ψ (levelRing ρ h ω φ r)) i.succ *
      zitterVel 1 (ω*r+φ) i.succ) ^ 2 = 1/2 := by
  obtain ⟨_,_,_,e,_,b,_⟩ := round_shell_ring hm eq hψ zero charge shell
    (levelRing_projection hr h ω φ) hω spots
  rw [levelRing_light_angle hr eq hψ zero charge (b r),e]
  norm_num

end Zitter.SelfField
