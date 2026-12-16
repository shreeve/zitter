/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MassArc

/-!
# Global current curves from any point of positive density

Run a unit field line through the signed distance supplied by
the mass oscillation. The addition in the time coordinate turns
this into an integral curve of the full current.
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

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- The field line σ starts at parameter zero on the slice of time s.
The second term advances time without changing spatial position. -/
def hopfRun (σ : ℝ → Spacetime) (z : ℂ) (m s t : ℝ) : Spacetime :=
  σ (massArc z m t - massArc z m s) + (t-s) • basis 0

theorem hopfRun_start (σ : ℝ → Spacetime) (z : ℂ) (m s : ℝ) :
    hopfRun σ z m s s = σ 0 := by simp [hopfRun]

theorem hopfRun_time (h : ∀ r, σ r 0 = s) (z : ℂ) (m t : ℝ) :
    hopfRun σ z m s t 0 = t := by simp [hopfRun, basis, h]

theorem hopfRun_examples :
    let σ := fun r : ℝ => r • basis 3
    hopfRun σ 0 1 0 (π/4) 3 = 0 ∧ hopfRun σ 1 1 0 (π/4) 3 = 1/2 ∧
    hopfRun σ 1 0 0 1 3 = 1 := by
  norm_num [hopfRun, massArc, massTurn, basis, show 2*(π/4) = π/2 by ring]

theorem hopfRun_deriv (d : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r) (z : ℂ) (m s t : ℝ) :
    HasDerivAt (hopfRun σ z m s)
      (basis 0 + (massTurn z m t).re • hopfUnit (hopfRun σ z m s t)) t := by
  have a := (d (massArc z m t - massArc z m s)).scomp t
    ((massArc_diff z m t).sub_const (massArc z m s))
  have w := a.add (((hasDerivAt_id' t).sub_const s).smul_const (basis 0))
  rw [one_smul, add_comm _ (basis 0)] at w
  rw [hopfRun, hopfUnit_time]
  exact w

theorem hopf_run_exists
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    ∃ (σ : ℝ → Spacetime) (z : ℂ), σ 0 = x ∧
      (∀ r, HasDerivAt σ (hopfUnit (σ r)) r) ∧ (∀ r, σ r 0 = x 0) ∧
      ‖z‖ ≤ 1 ∧ (∀ t, CurrentStep ψ (hopfRun σ z m (x 0)) t) ∧
      ∀ t, let w := hopfRun σ z m (x 0) t
           currentRate (ψ w) = basis 0 + (massTurn z m t).re • hopfUnit w := by
  obtain ⟨σ,z,e,d,a,hz,w⟩ := hopf_line_rate eq hψ zero charge pos
  have k (s) : 0 < waveCurrent (ψ (hopfRun σ z m (x 0) s)) 0 ∧
      currentRate (ψ (hopfRun σ z m (x 0) s)) =
        basis 0 + (massTurn z m s).re • hopfUnit (hopfRun σ z m (x 0) s) := by
    simp only [hopfRun, hopfUnit_time]
    exact w _ _
  refine ⟨σ,z,e,d,a,hz,fun s => ⟨hopfRun_time a z m s,(k s).1,?_⟩,fun s => (k s).2⟩
  rw [(k s).2]
  exact hopfRun_deriv d z m (x 0) s

theorem hopf_current_exists_unique
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    ∃! γ : ℝ → Spacetime, γ (x 0) = x ∧ ∀ s, CurrentStep ψ γ s := by
  obtain ⟨σ,z,e,_,_,_,d,_⟩ := hopf_run_exists eq hψ zero charge pos
  have a := (hopfRun_start σ z m (x 0)).trans e
  refine ⟨_,⟨a,d⟩,fun γ h => ?_⟩
  exact currentStep_unique (hψ.of_le (by decide)) h.2 d (h.1.trans a.symm)

theorem hopf_current_at
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r) (s : ℝ) :
    ∃ (σ : ℝ → Spacetime) (z : ℂ), σ 0 = γ s ∧
      (∀ r, HasDerivAt σ (hopfUnit (σ r)) r) ∧ (∀ r, σ r 0 = s) ∧
      ‖z‖ ≤ 1 ∧ γ = hopfRun σ z m s ∧
      ∀ t, currentRate (ψ (γ t)) = basis 0 + (massTurn z m t).re • hopfUnit (γ t) := by
  obtain ⟨σ,z,e,d,a,hz,c,w⟩ := hopf_run_exists eq hψ zero charge (path s).2.1
  rw [(path s).1] at c w a
  have b := currentStep_unique (hψ.of_le (by decide)) path c
    ((hopfRun_start σ z m s).trans e).symm
  exact ⟨σ,z,e,d,a,hz,b,by rw [b]; exact w⟩

end Zitter.SelfField
