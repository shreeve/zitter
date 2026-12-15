/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ContrastTransport

/-!
# The local overlap derivative in a plane of tangents

At positive density a change of time and an arbitrary
amount of instantaneous sliding along the field line are
enough to compute the derivative. No knowledge of the
acceleration or the rest of the path is necessary.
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

theorem contrast_diff (hψ : ContDiff ℝ 2 ψ) (pos : 0 < waveCurrent (ψ x) 0) :
    DifferentiableAt ℝ (sectorContrast ∘ ψ) x :=
  (sectorContrast_diff pos).comp x (hψ.differentiable (by decide) x)

theorem hopf_contrast_vertical
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ x) 0) :
    fderiv ℝ (sectorContrast ∘ ψ) x (basis 0) = ↑(2*m) * Complex.I * sectorContrast (ψ x) := by
  let f := fun r : ℝ => x + r • basis 0
  have a : f 0 = x := by simp [f]
  have d : HasDerivAt f (basis 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (basis 0)).const_add x
  have k : (sectorContrast ∘ ψ) ∘ f = massTurn (sectorContrast (ψ x)) m := by
    funext r
    have p : hopfU (f r) = 1 * hopfU x := by simp [f,hopfU,lossDen,basis]
    have q : hopfV (f r) = 1 * hopfV x := by simp [f,hopfV,lossDen,basis]
    have e := hopf_contrast_transport eq hψ zero charge norm_one p q
    rwa [show f r 0 - x 0 = r by simp [f,basis]] at e
  have h := (contrast_diff hψ pos).hasFDerivAt.comp_hasDerivAt_of_eq 0 d a.symm
  rw [k] at h
  simpa [massTurn] using h.unique (massTurn_diff _ _ _)

theorem hopf_contrast_along
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ x) 0) :
    fderiv ℝ (sectorContrast ∘ ψ) x (hopfUnit x) = 0 := by
  obtain ⟨σ,a,d,b,c⟩ := hopfArc_exists x
  have k : (sectorContrast ∘ ψ) ∘ σ = fun _ => sectorContrast (ψ x) := by
    funext r
    obtain ⟨z,hz,u,v⟩ := c r
    have e := hopf_contrast_transport eq hψ zero charge hz u v
    simpa only [Function.comp_apply,b,sub_self,massTurn,mul_zero,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,mul_one] using e
  have h := (contrast_diff hψ pos).hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) a.symm
  rw [k,a] at h
  exact h.unique (hasDerivAt_const _ _)

end Zitter.SelfField
