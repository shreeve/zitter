/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ContrastReadout

/-!
# An isolated lightlike event for every field-aligned tangent

Neither a circular trajectory nor an equation along a whole
interval is needed. Tangency at just one positive-density
point rules out even a sequence of null events approaching
it. Zero mass and nodes are explicitly excluded.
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

private theorem moving_phase_isolated {f : ℝ → ℂ} {c : ℂ} (hm : m ≠ 0)
    (hc : c ≠ 0) (d : HasDerivAt f (↑(2 * m) * Complex.I * f s) s) :
    ∀ᶠ r in 𝓝[≠] s, f r ≠ c := by
  by_cases w : f s = 0
  · exact (d.continuousAt.eventually_ne (w.trans_ne hc.symm)).filter_mono nhdsWithin_le_nhds
  exact d.eventually_ne (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hm)) Complex.I_ne_zero) w)

theorem hopf_aligned_isolated (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ (γ s)) 0)
    (d : HasDerivAt γ (basis 0 + b • hopfUnit (γ s)) s) :
    ∀ᶠ r in 𝓝[≠] s, ¬NullAt ψ (γ r) := by
  have a := hopf_contrast_deriv eq hψ zero charge pos d
  filter_upwards [moving_phase_isolated hm one_ne_zero a,
    moving_phase_isolated hm (neg_ne_zero.mpr one_ne_zero) a] with r h k
  intro v
  exact ((hopf_contrast_light eq hψ zero charge v.1).mp v).elim h k

theorem hopf_current_isolated (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (step : CurrentStep ψ γ s) :
    ∀ᶠ r in 𝓝[≠] s, ¬NullAt ψ (γ r) := by
  obtain ⟨_,a,d⟩ := step
  rw [hopf_point_rate eq hψ zero charge a] at d
  exact hopf_aligned_isolated hm eq hψ zero charge a d

theorem hopf_spots_cross (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    ¬ CurrentStep ψ γ s :=
  fun step => spots (hopf_current_isolated hm eq hψ zero charge step)

end Zitter.SelfField
