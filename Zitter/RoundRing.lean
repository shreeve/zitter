/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingFive

/-!
# Round density and accumulation of lightlike events

Even a single round shell suffices. The test on an arbitrary
lift has no speed assumption beyond its projected rotation.
Accumulation excludes isolated coincidences.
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

theorem round_ring_required (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (round : RadialDensity ψ t)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ ‖z‖ = 1 ∧
    (∀ r, (∫ y, dipoleDensity ψ r y) = 0) ∧ (∀ r, NullAt ψ (γ r)) ∧
    (∀ w, NullAt ψ w ↔ hopfRatio w = ringPoint z ω (w 0) ∨
      hopfRatio w = -ringPoint z ω (w 0)) := by
  obtain ⟨hq,_,k,n,e,b,d,_⟩ := hopf_ring_necessary hm eq hψ zero path charge hω spots
  have hg : |g| = 5 := by
    have a := (hopf_round_amplitude hψ (fun y => zero (slice t y)) charge round).2
    have c : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le b d
    exact a.resolve_left (by linarith)
  obtain ⟨_,w,u,r,_,f⟩ := ring_five hm hg eq hψ zero charge path hω spots
  refine ⟨hq,hg,w,(r t).mp round,u,fun r => (f _).mpr (.inl ?_),f⟩
  rw [(path r).1,(path r).2.2]

theorem round_shell_ring (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    q ≠ 0 ∧ |g| = 5 ∧ 2*m = ω ∧ ‖z‖ = 1 ∧
    (∀ r, (∫ y, dipoleDensity ψ r y) = 0) ∧ (∀ r, NullAt ψ (γ r)) ∧
    (∀ w, NullAt ψ w ↔ hopfRatio w = ringPoint z ω (w 0) ∨
      hopfRatio w = -ringPoint z ω (w 0)) := by
  have w (y) := zero (slice t y)
  obtain ⟨hq,k,b⟩ := hopf_amplitude hψ w charge
  have hg : g ≠ 0 := abs_pos.mp (by rw [b]; positivity)
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  have r := (radial_shell_iff hq hg hψ w i).mpr ⟨P,shell⟩
  exact round_ring_required hm eq hψ zero charge r path hω spots

end Zitter.SelfField
