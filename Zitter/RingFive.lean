/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingContrast

/-!
# Rigidity of a rotating lightlike pattern at strength five

The test only requires a nonzero finite charge. At either
sign of the field, a set of positive-density null events
with a finite accumulation time determines the complete
locus, the axial dipole, and a relative density measurement.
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

theorem ring_five_positive (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q 5) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 5) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    z ≠ 0 ∧ 2*m = ω ∧
    (∀ r, (∫ y, dipoleDensity ψ r y) = 0) ∧
    (∀ r, RadialDensity ψ r ↔ ‖z‖ = 1) ∧
    (∀ r, 0 < waveCurrent (ψ (slice r ![0,0,1])) 0 ∧
      waveCurrent (ψ (slice r ![1,0,0])) 0 = ‖z‖^2 * waveCurrent (ψ (slice r ![0,0,1])) 0) ∧
    (∀ w, NullAt ψ w ↔ hopfRatio w = ringPoint z ω (w 0) ∨
      hopfRatio w = -ringPoint z ω (w 0)) := by
  have hq := (hopf_amplitude hψ (fun y => zero (slice t y)) charge).1
  have c (r) := (hopf_charge_static eq hψ zero r t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ 0).trans_ne (c 0))
  have l := (hopf_pair_classification hq m 1 ψ).mp
  rw [show (3 + 2 * ↑(1:ℕ) : ℝ) = 5 by norm_num] at l
  obtain ⟨⟨p,r⟩,⟨hp,hr,e⟩,_⟩ := l ⟨hψ,eq,zero,i⟩
  rw [e] at spots
  obtain ⟨hz,d,u,ε,hu,he,b⟩ := ring_linear hm hp hr path hω spots
  rw [e,b] at c ⊢
  refine ⟨hz,d,fun r => diagonal_dipole (c r),diagonal_round_iff hu hz he m,
    diagonal_contrast hu hz he m,?_⟩
  rw [← d]
  exact diagonal_NullAt_iff hu hz he m

theorem ring_five (hm : 0 < m) (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    z ≠ 0 ∧ 2*m = ω ∧
    (∀ r, (∫ y, dipoleDensity ψ r y) = 0) ∧
    (∀ r, RadialDensity ψ r ↔ ‖z‖ = 1) ∧
    (∀ r, 0 < waveCurrent (ψ (slice r ![0,0,1])) 0 ∧
      waveCurrent (ψ (slice r ![1,0,0])) 0 = ‖z‖^2 * waveCurrent (ψ (slice r ![0,0,1])) 0) ∧
    (∀ w, NullAt ψ w ↔ hopfRatio w = ringPoint z ω (w 0) ∨
      hopfRatio w = -ringPoint z ω (w 0)) := by
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h] at hg
    rw [hg] at eq zero
    exact ring_five_positive hm eq hψ zero charge path hω spots
  rw [abs_of_nonpos h] at hg
  obtain ⟨e,v⟩ := hopf_flip_full eq hψ zero
  rw [hg] at e v
  obtain ⟨a,b,d,r,p,w⟩ := ring_five_positive hm e (flip_smooth hψ) v
    ((flip_charge ψ t).trans_ne charge) path hω (s := s) (spots.mono fun _ k => NullAt_flip.mpr k)
  simp only [flip_dipole_integral,neg_eq_zero] at d
  simp only [RadialDensity,flip_density] at p r
  simp only [NullAt_flip] at w
  exact ⟨a,b,d,r,p,w⟩

end Zitter.SelfField
