/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingEndpoints

/-!
# Equatorial endpoints versus a full interval at variable height

These are existence statements in units of the prescribed
field length, for light-speed labels on a null set. They
impose no interpretation as paths of the current.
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

theorem round_zitter_spectrum (hm : 0 < m) (q g ω : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        NullHelix ψ ω) ↔
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ (ω = √2-1 ∨ ω = √2+1) := by
  by_cases h : 0 < ω
  · have e := round_ring_spectrum hm q g (zitter_projection h.ne')
    rwa [ringRatio_unit_iff h] at e
  have b : 2*m ≠ ω := by linarith
  simp [NullHelix,h,b]

theorem round_height_spectrum (hm : 0 < m) (q g ω φ : ℝ) :
    (∃ h, ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        0 < ω ∧ ∀ t, NullAt ψ (levelRing (1/ω) h ω φ t)) ↔
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ √2-1 ≤ ω ∧ ω ≤ √2+1 := by
  by_cases hω : 0 < ω
  · simp only [round_level_spectrum hm (by positivity : 0 < 1/ω),exists_and_left,
      torus_heights, torus_reciprocal hω]
  have b : 2*m ≠ ω := by linarith
  simp [hω,b]

theorem round_mass_interval (hm : 0 < m) (q g φ : ℝ) :
    (∃ h, ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        0 < (2*m) ∧ ∀ t, NullAt ψ (levelRing (1/(2*m)) h (2*m) φ t)) ↔
    q ≠ 0 ∧ |g| = 5 ∧ (√2-1)/2 ≤ m ∧ m ≤ (√2+1)/2 := by
  rw [round_height_spectrum hm, and_iff_right rfl, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm m 2]

end Zitter.SelfField
