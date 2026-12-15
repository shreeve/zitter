/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ContrastLight

/-!
# A polynomial representative for either sign

The normalized overlap and the null condition are both
unchanged by sector conjugation. This permits a single
transport law for the two signs of the prescribed field.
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

private theorem positive_pair (hg : 0 ≤ g)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ (k : ℕ) (p r : Polynomial ℂ), |g| = 3 + 2*k ∧ p.natDegree ≤ k ∧
      r.natDegree ≤ k ∧ ψ = hopfPair k p r m := by
  obtain ⟨hq,k,b⟩ := hopf_amplitude hψ (fun y => zero (slice t y)) charge
  have c := (hopf_charge_static eq hψ zero 0 t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ 0).trans_ne c)
  have w := (abs_of_nonneg hg).symm.trans b
  rw [w] at eq zero
  obtain ⟨⟨p,r⟩,⟨hp,hr,e⟩,_⟩ :=
    (hopf_pair_classification hq m k ψ).mp ⟨hψ,eq,zero,i⟩
  exact ⟨k,p,r,b,hp,hr,e⟩

theorem hopf_signed_pair
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ (k : ℕ) (p r : Polynomial ℂ), |g| = 3 + 2*k ∧ p.natDegree ≤ k ∧ r.natDegree ≤ k ∧
      (ψ = hopfPair k p r m ∨ (fun w => sectorFlip (ψ w)) = hopfPair k p r m) := by
  rcases le_total 0 g with h|h
  · obtain ⟨k,p,r,e,b,d,w⟩ := positive_pair h eq hψ zero charge
    exact ⟨k,p,r,e,b,d,.inl w⟩
  obtain ⟨a,b⟩ := hopf_flip_full eq hψ zero
  obtain ⟨k,p,r,e,l,d,w⟩ := positive_pair (neg_nonneg.mpr h) a (flip_smooth hψ) b
    ((flip_charge ψ t).trans_ne charge)
  exact ⟨k,p,r,(abs_neg g).symm.trans e,l,d,.inr w⟩

theorem pair_contrast_light (k : ℕ) (p r : Polynomial ℂ) (m : ℝ) (x : Spacetime)
    (d : 0 < waveCurrent (hopfPair k p r m x) 0) :
    NullAt (hopfPair k p r m) x ↔
      sectorContrast (hopfPair k p r m x) = 1 ∨ sectorContrast (hopfPair k p r m x) = -1 := by
  have e := loss_contrast_light m (hopfForm k p x) (hopfForm k r x) x d
  unfold NullAt at e ⊢
  simp only [hopfPair]
  exact e

theorem hopf_contrast_light
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ x) 0) :
    NullAt ψ x ↔ sectorContrast (ψ x) = 1 ∨ sectorContrast (ψ x) = -1 := by
  obtain ⟨k,p,r,_,_,_,e⟩ := hopf_signed_pair eq hψ zero charge
  have a := pair_contrast_light k p r m x
  rcases e with e|e
  · rw [e] at pos ⊢
    exact a pos
  rw [← e] at a
  have u := a (by rwa [flip_density])
  rw [NullAt_flip,sectorContrast_flip] at u
  exact u

end Zitter.SelfField
