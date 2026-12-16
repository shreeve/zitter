/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfClock

/-!
# Spectrum of the prescribed family

At every real mass the same amplitudes work. A zero mode at just
one finite slice already forces this list. Conversely we produce
normalized four-component solutions, for all times and both signs.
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

theorem hopf_clock_exists (hq : q ≠ 0) (m : ℝ) (k : ℕ) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, spatialAction q (hopfPotential q (3 + 2*k)) ψ x = 0) ∧
      ∀ x, kineticColumn q (hopfPotential q (3 + 2*k)) ψ 0 x =
        m • CorrelationCircle.B.mulVec (ψ x) := by
  let L : List (ℂ × ℂ) := List.replicate k (1, 0)
  have len : L.length = k := List.length_replicate
  have good : (0, 0) ∉ L := by simp [L, List.mem_replicate]
  refine ⟨hopfClock L m, hopfClock_smooth _ _, hopfClock_charge good _,
    fun x => ?_, hopfClock_rate _ _ _ _⟩
  simpa only [len] using hopfClock_zero hq L m x

/-- The complete amplitude list. Spatial zero, finite norm and
regularity are enough for necessity. Sufficiency realizes the
whole time evolution at any prescribed mass. -/
theorem hopf_spectrum (q g m : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ t, chargeAt ψ t = 1) ∧ ∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ↔
    q ≠ 0 ∧ ∃ k : ℕ, |g| = 3 + 2 * k := by
  constructor
  · rintro ⟨ψ,hψ,_,charge,zero⟩
    exact hopf_amplitude (t := 0) hψ (fun _ => zero _) ((charge 0).trans_ne one_ne_zero)
  rintro ⟨hq,k,h⟩
  have good : ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      ∀ x, kineticColumn q (hopfPotential q g) ψ 0 x =
        m • CorrelationCircle.B.mulVec (ψ x) := by
    rcases le_total 0 g with p|p
    · rw [abs_of_nonneg p] at h
      rw [h]
      exact hopf_clock_exists hq m k
    rw [abs_of_nonpos p] at h
    obtain ⟨ψ,hψ,charge,z,r⟩ := hopf_clock_exists (neg_ne_zero.mpr hq) m k
    rw [← h, hopf_double_neg] at z r
    refine ⟨fun x => sectorFlip (ψ x), flip_smooth hψ, fun t => ?_, fun x => ?_, fun x => ?_⟩
    · rw [flip_charge, charge]
    · have e := flip_action hψ (-q) (hopfPotential q g) x
      rw [neg_neg, z] at e
      rw [e]
      funext i
      fin_cases i <;> simp [sectorFlip]
    · simpa only [neg_neg] using flip_mass_rate hψ (r x)
  obtain ⟨ψ,hψ,charge,z,r⟩ := good
  refine ⟨ψ,hψ,?_,charge,z⟩
  apply dirac_of_spatialAction (hψ.differentiable (by decide))
  intro x
  rw [z, r, sub_self]

theorem hopf_slice_spectrum (q g t : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ chargeAt ψ t ≠ 0 ∧
      ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0) ↔
    q ≠ 0 ∧ ∃ k : ℕ, |g| = 3 + 2 * k := by
  constructor
  · rintro ⟨ψ,hψ,charge,zero⟩
    exact hopf_amplitude hψ zero charge
  intro h
  obtain ⟨ψ,hψ,_,charge,z⟩ := (hopf_spectrum q g 0).mpr h
  exact ⟨ψ,hψ,(charge t).trans_ne one_ne_zero,fun _ => z _⟩

/-- Allowed positive and negative examples, and an intervening
forbidden one even with unrestricted time evolution. -/
theorem hopf_spectrum_examples (hq : q ≠ 0) (t : ℝ) :
    let admits (g : ℝ) := ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ chargeAt ψ t ≠ 0 ∧
      ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0
    admits 3 ∧ admits (-5) ∧ ¬ admits 4 ∧ ¬ admits 1 := by
  dsimp only
  simp only [hopf_slice_spectrum]
  refine ⟨⟨hq,0,by norm_num⟩,⟨hq,1,by norm_num⟩,?_,?_⟩
  · rintro ⟨_,k,h⟩
    norm_num at h
    have : 4 = 3 + 2*k := by exact_mod_cast h
    omega
  rintro ⟨_,k,h⟩
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Even where a higher mode has nodes, a nonzero total charge
prevents a purely magnetic Hopf field from being its Maxwell field. -/
theorem hopf_not_self (hq : q ≠ 0) (g : ℝ) (charge : chargeAt ψ t ≠ 0) :
    ¬ MaxwellSource q (hopfPotential q g) ψ := by
  intro src
  have d (i : Fin 3) (y : Space) : pd (fun _ => 0) i y = 0 := by simp [pd]
  have e (y : Space) : waveCurrent (ψ (slice t y)) 0 = 0 := by
    have k := gauss_slice src (hopfPotential_smooth hq g) t y
    simp only [hopf_strength hq, loss_electric hq, mul_zero, d, Finset.sum_const_zero,
      eq_neg_iff_add_eq_zero, zero_add, mul_eq_zero] at k
    exact k.resolve_left hq
  apply charge
  rw [← profile_charge]
  simp [profile, e]

end Zitter.SelfField
