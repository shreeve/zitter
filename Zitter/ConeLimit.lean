/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ConeReference

/-!
# Mass from a single lightlike encounter

Only instantaneous alignment is required. The sampling curve
need not be a current curve nearby. A fixed spatial probe
and a probe comoving just at the encounter give the same
coefficient when timed in the same coordinates.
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

theorem sine_square_limit (ω s : ℝ) :
    Tendsto (fun r => sin (ω*(r-s)) ^ 2 / (r-s)^2) (𝓝[≠] s) (𝓝 (ω^2)) := by
  have d := (((hasDerivAt_id' s).sub_const s).const_mul ω).sin
  simpa [slope_def_field,div_pow] using d.tendsto_slope.pow 2

theorem hopf_cone_limit {c : ℝ}
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spot : NullAt ψ (γ s)) (d : HasDerivAt γ (c • basis 0 + b • hopfUnit (γ s)) s) :
    Tendsto (fun r => Q (currentRate (ψ (γ r))) / (r-s)^2) (𝓝[≠] s) (𝓝 ((2*m*c)^2)) := by
  obtain ⟨η,e,f,h⟩ := hopf_reference_path eq hψ zero charge spot s b c
  obtain ⟨L,k⟩ := current_cone_limit (v := c • basis 0 + b • hopfUnit (γ s))
    (hψ.differentiable (by decide) _) spot s
  have a := k η e f
  simp only [h] at a
  rw [← tendsto_nhds_unique a (sine_square_limit _ _)]
  exact k γ rfl d

theorem current_step_cone_limit
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (step : CurrentStep ψ γ s) (light : Q (waveCurrent (ψ (γ s))) = 0) :
    Tendsto (fun r => Q (currentRate (ψ (γ r))) / (r-s)^2) (𝓝[≠] s) (𝓝 ((2*m)^2)) := by
  obtain ⟨_,a,d⟩ := step
  rw [hopf_point_rate eq hψ zero charge a, ← one_smul ℝ (basis 0)] at d
  simpa only [mul_one] using hopf_cone_limit eq hψ zero charge ⟨a,light⟩ d

theorem fixed_probe_cone_limit
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spot : NullAt ψ x) :
    Tendsto (fun r : ℝ => Q (currentRate (ψ (x + r • basis 0))) / r^2)
      (𝓝[≠] 0) (𝓝 ((2*m)^2)) := by
  let f := fun r : ℝ => x + r • basis 0
  have a : f 0 = x := by simp [f]
  have d : HasDerivAt f ((1:ℝ) • basis 0 + (0:ℝ) • hopfUnit (f 0)) 0 := by
    rw [zero_smul,add_zero]
    exact ((hasDerivAt_id' (0:ℝ)).smul_const (basis 0)).const_add x
  have b : NullAt ψ (f 0) := by rwa [a]
  simpa only [sub_zero,mul_one] using hopf_cone_limit eq hψ zero charge b d

end Zitter.SelfField
