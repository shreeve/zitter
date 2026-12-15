/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CurrentCone

/-!
# A reference path with exactly sinusoidal light-cone deficit

A point that starts at light speed may be sampled along any
linearly timed motion on the same field line. The squared
speed is independent of the sliding rate along that line.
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

theorem hopf_rate_deficit {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate v = basis 0 + s • hopfUnit x) : Q (currentRate v) = 1 - s^2 := by
  rw [currentRate,QuadraticMap.map_smul,smul_eq_mul,hopf_rate_square h e]
  field_simp

theorem massTurn_deficit (hz : ‖z‖ ≤ 1) (d : (massTurn z m s).re ^ 2 = 1) (r : ℝ) :
    1 - (massTurn z m (s+r)).re ^ 2 = sin (2*m*r)^2 := by
  rw [massTurn_add,Complex.mul_re,(massTurn_extreme hz d).2,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re,mul_pow,d,one_mul]
  linarith [sin_sq_add_cos_sq (2*m*r)]

theorem hopf_reference_path
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spot : NullAt ψ x) (s b c : ℝ) :
    ∃ η : ℝ → Spacetime, η s = x ∧ HasDerivAt η (c • basis 0 + b • hopfUnit x) s ∧
      ∀ r, Q (currentRate (ψ (η r))) = sin (2*m*c*(r-s)) ^ 2 := by
  obtain ⟨σ,z,a,d,_,hz,u⟩ := hopf_line_rate eq hψ zero charge spot.1
  have k := (u 0 (x 0)).2
  simp only [a,sub_self,zero_smul,add_zero] at k
  have v := (hopf_rate_null_iff spot.1.ne' k).mp spot.2
  let η := fun r => σ (b*(r-s)) + (c*(r-s)) • basis 0
  refine ⟨η,by simp [η,a],?_,fun r => ?_⟩
  · have f := ((hasDerivAt_id' s).sub_const s).const_mul b
    have i := (d (b*(s-s))).scomp s f
    have l := (((hasDerivAt_id' s).sub_const s).const_mul c).smul_const (basis 0)
    have g := i.add l
    rw [sub_self,mul_zero,a,mul_one,mul_one,add_comm (b • hopfUnit x)] at g
    exact g
  have e := u (b*(r-s)) (x 0 + c*(r-s))
  simp only [add_sub_cancel_left] at e
  rw [hopf_rate_deficit e.1.ne' e.2,massTurn_deficit hz v, mul_assoc (2*m)]

end Zitter.SelfField
