/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FirstStop

/-!
# Recovering the mass from a path with a changed parameter

The length must still be calibrated in external units. The clock
used to traverse the curve can be changed by any continuously
differentiable function with strictly positive derivative.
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

theorem currentStep_null_reparam {f : ℝ → ℝ} {b : ℝ}
    (w : CurrentStep ψ γ (f s)) (d : HasDerivAt f b s) (p : 0 < b) :
    Q (deriv (γ ∘ f) s) = 0 ↔ Q (waveCurrent (ψ (γ (f s)))) = 0 := by
  rw [(w.2.2.scomp s d).deriv, currentRate, smul_smul, QuadraticMap.map_smul, smul_eq_mul]
  exact mul_eq_zero.trans (or_iff_right (by have := w.2.1; positivity))

theorem hopf_spatial_ruler (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    {f f' : ℝ → ℝ} (d : ∀ s, HasDerivAt f (f' s) s) (p : ∀ s, 0 < f' s) (c : Continuous f')
    (light : Q (deriv (γ ∘ f) s) = 0) (stop : FirstStop (γ ∘ f) s r) :
    pathTravel (γ ∘ f) s r = 1 / (2*m) ∧ m = 1 / (2 * pathTravel (γ ∘ f) s r) := by
  have l := (currentStep_null_reparam (path (f s)) (d s) (p s)).mp light
  have h : Differentiable ℝ γ := fun t => (path t).2.2.differentiableAt
  have a := (firstStop_reparam h d p).mp stop
  have v := hopf_light_path eq hψ zero charge path l
  have w : Continuous (pathSpeed γ) := by
    rw [show pathSpeed γ = fun t => |cos (2 * m * (t - f s))| from funext v]
    fun_prop
  rw [pathTravel_reparam h w d p c]
  exact ⟨cosine_stop_travel hm v a, hopf_travel_mass hm eq hψ zero charge path l a⟩

theorem hopfChord_abs (x : Spacetime) (s : ℝ) :
    hopfChord x |s| = hopfChord x s := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  simp [hopfChord, mul_neg, neg_div]

theorem hopf_light_displacement (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (r : ℝ) :
    spatialSeparation (γ s) (γ (s+r)) =
      hopfChord (γ s) (sin (2*m*r) / (2*m)) := by
  obtain ⟨σ,z,e,d,_,hz,b,h⟩ := hopf_current_at eq hψ zero charge path s
  have k := (hopf_rate_null_iff (path s).2.1.ne' (h s)).mp light
  have a := (massTurn_extreme hz k).2
  have u : |(massTurn z m s).re| = 1 := by
    rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
  have w : γ (s+r) = σ (massArc z m (s+r) - massArc z m s) + (s+r-s) • basis 0 := by
    rw [b, hopfRun]
  rw [w, spatialSeparation_time, ← e, hopfArc_chord d]
  rw [← hopfChord_abs, ← hopfChord_abs _ (sin _ / _)]
  rw [massArc, massArc, ite_eq_right hm, ite_eq_right hm, massTurn_add,
    Complex.mul_im, a, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, zero_div, sub_zero,
    abs_div, abs_mul, u, one_mul, abs_div]

theorem hopf_stop_chord (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r) :
    spatialSeparation (γ s) (γ r) = hopfChord (γ s) (1 / (2*m)) := by
  rw [stop.unique (hopf_first_stop hm eq hψ zero charge path light).1,
    hopf_light_displacement hm.ne' eq hψ zero charge path light,
    show 2*m*(π/(4*m)) = π/2 by field_simp; ring, sin_pi_div_two]

end Zitter.SelfField
