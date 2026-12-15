/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ContrastDerivative

/-!
# A local mass reading from the relative phase

The observer can move in either direction along the field.
Only the instantaneous tangent matters. The derivative of
the normalized overlap measures the mass whenever the
overlap is visible. No clock is available at a silent point.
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

theorem hopf_contrast_deriv
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ (γ s)) 0)
    (d : HasDerivAt γ (basis 0 + b • hopfUnit (γ s)) s) :
    HasDerivAt (fun r => sectorContrast (ψ (γ r)))
      (↑(2*m) * Complex.I * sectorContrast (ψ (γ s))) s := by
  have h := (contrast_diff hψ pos).hasFDerivAt.comp_hasDerivAt s d
  rw [map_add,map_smul,hopf_contrast_vertical eq hψ zero charge pos,
    hopf_contrast_along eq hψ zero charge pos, smul_zero,add_zero] at h
  exact h

theorem current_contrast_deriv
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (step : CurrentStep ψ γ s) :
    HasDerivAt (fun r => sectorContrast (ψ (γ r)))
      (↑(2*m) * Complex.I * sectorContrast (ψ (γ s))) s := by
  obtain ⟨_,a,d⟩ := step
  rw [hopf_point_rate eq hψ zero charge a] at d
  exact hopf_contrast_deriv eq hψ zero charge a d

theorem current_contrast_mass
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (step : CurrentStep ψ γ s) (visible : sectorContrast (ψ (γ s)) ≠ 0) :
    deriv (fun r => sectorContrast (ψ (γ r))) s /
      (2 * Complex.I * sectorContrast (ψ (γ s))) = ↑m := by
  rw [(current_contrast_deriv eq hψ zero charge step).deriv,
    div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) visible)]
  push_cast
  ring

end Zitter.SelfField
