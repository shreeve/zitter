/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundAmplitude

/-!
# Existence in both orientations

Strengths three and five each give a normalized wave at every
mass with the same spherical density. At seven the magnetic
field still admits zero modes but their densities break spherical
symmetry on every normalized slice.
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

theorem hopf_flip_full
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0) :
    DiracMatrixA m 1 (-q) (hopfPotential (-q) (-g)) (fun x => sectorFlip (ψ x)) ∧
    ∀ x, spatialAction (-q) (hopfPotential (-q) (-g)) (fun x => sectorFlip (ψ x)) x = 0 := by
  rw [hopf_double_neg]
  have w (x : Spacetime) :
      spatialAction (-q) (hopfPotential q g) (fun x => sectorFlip (ψ x)) x = 0 := by
    rw [flip_action hψ, zero]
    funext i
    fin_cases i <;> simp [sectorFlip]
  refine ⟨dirac_of_spatialAction ((flip_smooth hψ).differentiable (by decide)) ?_, w⟩
  intro x
  have k := zero x
  rw [spatialAction_time eq (hψ.differentiable (by decide)), sub_eq_zero] at k
  rw [w, flip_mass_rate hψ k, sub_self]

theorem positive_round_exists (hq : q ≠ 0) (m : ℝ) (hg : g = 3 ∨ g = 5) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
      ∀ t, RadialDensity ψ t := by
  rcases hg with rfl|rfl
  · rw [(hopfPotential_examples q).2]
    exact ⟨lossClock m, lossClock_smooth m, lossClock_dirac hq m,
      loss_zero_mode hq m _ _, lossClock_charge m, radial_lossClock m⟩
  refine ⟨rotatedPair m 0, rotatedPair_smooth _ _, rotatedPair_dirac hq _ _,
    rotatedPair_zero hq _ _, rotatedPair_charge _ _, fun t x w hx hw e => ?_⟩
  rw [rotatedPair_density, rotatedPair_density]
  exact radial_lossClock _ _ _ _ hx hw e

theorem hopf_round_spectrum (q g m : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
      ∀ t, RadialDensity ψ t) ↔ q ≠ 0 ∧ (|g| = 3 ∨ |g| = 5) := by
  constructor
  · rintro ⟨ψ,hψ,_,zero,charge,round⟩
    exact hopf_round_amplitude hψ (fun _ => zero _) ((charge 0).trans_ne one_ne_zero) (round 0)
  rintro ⟨hq,h⟩
  rcases le_total 0 g with p|p
  · rw [abs_of_nonneg p] at h
    exact positive_round_exists hq m h
  rw [abs_of_nonpos p] at h
  obtain ⟨ψ,hψ,eq,zero,charge,round⟩ := positive_round_exists (neg_ne_zero.mpr hq) m h
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  rw [neg_neg, neg_neg] at e z
  exact ⟨_, flip_smooth hψ,e,z,fun t => (flip_charge ψ t).trans (charge t),
    fun t => flip_radial (round t)⟩

theorem hopf_seven_nonradial (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q 7) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ x w : Spacetime, x 0 = t ∧ w 0 = t ∧ lossDen x = 2 ∧ lossDen w = 2 ∧
      waveCurrent (ψ x) 0 ≠ waveCurrent (ψ w) 0 := by
  obtain ⟨hq,_⟩ := hopf_amplitude hψ zero charge
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  by_contra! h
  have d : RadialDensity ψ t := by
    apply (radial_shell_iff hq (by norm_num : (7:ℝ) ≠ 0) hψ zero i).mpr
    refine ⟨waveCurrent (ψ (slice t ![1,0,0])) 0, fun w hw k => h _ _ hw rfl k ?_⟩
    norm_num [slice, lossDen]
  have a := (hopf_round_amplitude hψ zero charge d).2
  norm_num at a

end Zitter.SelfField
