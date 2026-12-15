/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LevelTorus

/-!
# All horizontal circles for the round family

Here the pattern speed is free. For light-speed labels we
impose ρ ω = 1 separately. A single round shell suffices in
the necessary direction.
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

theorem level_ring_spectrum (hm : 0 < m) (hr : 0 < ρ) (q g h ω φ : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
        0 < ω ∧ ∀ t, NullAt ψ (levelRing ρ h ω φ t)) ↔
    0 < ω ∧ q ≠ 0 ∧ ¬(ρ = 1 ∧ h = 0) ∧
      ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧ 2*m = n*ω := by
  have e := hopf_ring_spectrum hm q g (levelRing_projection hr h ω φ)
  rwa [ne_eq (levelRatio ρ h φ),levelRatio_zero hr] at e

theorem round_level_spectrum (hm : 0 < m) (hr : 0 < ρ) (q g h ω φ : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        0 < ω ∧ ∀ t, NullAt ψ (levelRing ρ h ω φ t)) ↔
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ (ρ-√2)^2 + h^2 = 1 := by
  rw [round_ring_spectrum hm q g (levelRing_projection hr h ω φ),levelRatio_torus hr]

theorem round_level_required (hm : 0 < m) (hr : 0 < ρ)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (hω : 0 < ω)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (levelRing ρ h ω φ r)) :
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ (ρ-√2)^2 + h^2 = 1 ∧
    (∀ r, (∫ y, dipoleDensity ψ r y) = 0) ∧
    (∀ r, NullAt ψ (levelRing ρ h ω φ r)) := by
  obtain ⟨a,b,w,u,f,d,_⟩ := round_shell_ring hm eq hψ zero charge shell
    (levelRing_projection hr h ω φ) hω spots
  exact ⟨a,b,w,(levelRatio_torus hr h φ).mp u,f,d⟩

end Zitter.SelfField
