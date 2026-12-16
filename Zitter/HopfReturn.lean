/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfRun

/-!
# Return of a massive current curve and the fate of a lightlike event

The density stays positive on the line. For nonzero mass a local
lightlike event is followed by a stop and a return through the
same spatial point in the opposite direction. There is no
lightlike segment, even for a path defined only locally.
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

theorem hopf_rate_null_iff {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate v = basis 0 + s • hopfUnit x) :
    Q (waveCurrent v) = 0 ↔ s^2 = 1 := by
  rw [hopf_rate_square h e, mul_eq_zero, or_iff_right (pow_ne_zero _ h), sub_eq_zero, eq_comm]

theorem hopf_no_null_interval (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ᶠ r in 𝓝 s, CurrentStep ψ γ r) :
    ¬∀ᶠ r in 𝓝 s, Q (waveCurrent (ψ (γ r))) = 0 := by
  obtain ⟨a,b,_⟩ := path.self_of_nhds
  obtain ⟨σ,z,e,_,_,hz,c,w⟩ := hopf_run_exists eq hψ zero charge b
  rw [a] at c w
  have h := currentStep_local_unique (hψ.of_le (by decide)) path (Eventually.of_forall c)
    ((hopfRun_start σ z m s).trans e).symm
  intro u
  apply massTurn_no_null hm hz s
  filter_upwards [h,u] with r hr hu
  rw [hr] at hu
  exact (hopf_rate_null_iff (c r).2.1.ne' (w r)).mp hu

theorem hopf_run_return (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s : ℝ) :
    γ (s + π/m) = γ s + (π/m) • basis 0 := by
  obtain ⟨σ,z,e,_,_,_,b,_⟩ := hopf_current_at eq hψ zero charge path s
  conv_lhs => rw [b, hopfRun, massArc_periodic hm, sub_self, e, add_sub_cancel_left]

theorem hopf_half_reversal (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s : ℝ) :
    hopfSpeed (ψ (γ (s+π/(2*m)))) (γ (s+π/(2*m))) = -hopfSpeed (ψ (γ s)) (γ s) := by
  obtain ⟨_,z,_,_,_,_,_,h⟩ := hopf_current_at eq hψ zero charge path s
  rw [hopf_rate_reading (path _).2.1.ne' (h _), hopf_rate_reading (path s).2.1.ne' (h s),
    massTurn_half hm, Complex.neg_re]

theorem hopf_light_speed
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (r : ℝ) :
    hopfSpeed (ψ (γ (s+r))) (γ (s+r)) = hopfSpeed (ψ (γ s)) (γ s) * cos (2*m*r) := by
  obtain ⟨_,z,_,_,_,hz,_,h⟩ := hopf_current_at eq hψ zero charge path s
  have k := (hopf_rate_null_iff (path s).2.1.ne' (h s)).mp light
  rw [hopf_rate_reading (path _).2.1.ne' (h _), hopf_rate_reading (path s).2.1.ne' (h s),
    massTurn_add, Complex.mul_re, (massTurn_extreme hz k).2, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

theorem hopf_light_stop_return (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) :
    HasDerivAt γ (basis 0) (s + π/(4*m)) ∧
    γ (s + π/(2*m)) = γ s + (π/(2*m)) • basis 0 ∧
    hopfSpeed (ψ (γ (s+π/(2*m)))) (γ (s+π/(2*m))) = -hopfSpeed (ψ (γ s)) (γ s) := by
  obtain ⟨σ,z,e,_,_,hz,b,h⟩ := hopf_current_at eq hψ zero charge path s
  have k := (hopf_rate_null_iff (path s).2.1.ne' (h s)).mp light
  have a := (massTurn_extreme hz k).2
  refine ⟨?_,?_,hopf_half_reversal hm eq hψ zero charge path s⟩
  · have d := (path (s + π/(4*m))).2.2
    rwa [h, massTurn_quarter hm, Complex.mul_I_re, a, neg_zero, zero_smul, add_zero] at d
  conv_lhs =>
    rw [b, hopfRun, massArc, massArc, ite_eq_right hm, ite_eq_right hm,
      massTurn_half hm, Complex.neg_im, a, neg_zero, sub_self, e, add_sub_cancel_left]

end Zitter.SelfField
