/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SignedPair

/-!
# A normalized two-component clock on each Hopf fibre

Compare any two points on a fibre, even at different times.
The common phase of the two homogeneous polynomials and the
change of their common density factor cancel exactly.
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

theorem hopfPair_contrast (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ)
    {w : Spacetime}
    (hu : ‖u‖ = 1) (a : hopfU w = u * hopfU x) (b : hopfV w = u * hopfV x) :
    sectorContrast (hopfPair k p p' m w) =
      massTurn (sectorContrast (hopfPair k p p' m x)) m (w 0-x 0) := by
  have c : ‖u^k‖ = 1 := by rw [norm_pow,hu,one_pow]
  have d (A B : ℂ) : 2 * star (u^k * A) * (u^k * B) = 2 * star A * B := by
    have h : star (u^k) * u^k = 1 := by rw [← complex_sq_eq,c,one_pow,Complex.ofReal_one]
    rw [star_mul]
    linear_combination 2 * star A * B * h
  have a1 (z : ℂ) : massTurn (massTurn z m (x 0)) m (w 0-x 0) = massTurn z m (w 0) := by
    rw [massTurn,← massTurn_add,show x 0 + (w 0-x 0) = w 0 by ring]
  rw [hopfPair,hopfPair,loss_contrast,loss_contrast,hopfForm_phase a b,hopfForm_phase a b,
    d,norm_mul,norm_mul,c,one_mul,one_mul,a1]

theorem hopf_contrast_transport
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    {w : Spacetime}
    (hu : ‖u‖ = 1) (a : hopfU w = u * hopfU x) (b : hopfV w = u * hopfV x) :
    sectorContrast (ψ w) = massTurn (sectorContrast (ψ x)) m (w 0-x 0) := by
  obtain ⟨k,p,r,_,_,_,e⟩ := hopf_signed_pair eq hψ zero charge
  have d := hopfPair_contrast k p r m hu a b
  rcases e with e|e
  · rwa [e]
  rw [← e] at d
  simpa only [sectorContrast_flip] using d

end Zitter.SelfField
