/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingContinuation

/-!
# The integer forced by the time phase

At any nonzero value of the pair, a return of the chart point
forces the mass phase to return too. The exceptional unit-radius
path has a constant chart point, impossible for a positive mass.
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

theorem phase_integer (hω : 0 < ω) (hm : 0 < m)
    (h : helixPhase (2 * m) (2 * π / ω) = 1) :
    ∃ n : ℕ, 0 < n ∧ 2 * m = n * ω := by
  obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp h
  have e := congrArg Complex.im hl
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im] at e
  have b : 2*m = l*ω := by
    have p := pi_pos
    field_simp at e
    apply mul_right_cancel₀ pi_pos.ne'
    linear_combination e/2
  have u : 0 < (l : ℝ) := pos_of_mul_pos_left (b ▸ mul_pos (by norm_num) hm) hω.le
  have a : 0 < l := by exact_mod_cast u
  refine ⟨l.toNat,by omega,?_⟩
  rwa [show (l.toNat:ℝ) = l by exact_mod_cast Int.toNat_of_nonneg a.le]

theorem ring_lock_winding (hm : 0 < m) (hω : 0 < ω) {ε : ℂ}
    (he : ε = 1 ∨ ε = -1) (nz : p.eval (ringPoint z ω t) ≠ 0)
    (lock : ∀ t, p'.eval (ringPoint z ω t) * helixPhase (2 * m) t = ε * p.eval (ringPoint z ω t)) :
    z ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ 2 * m = n * ω := by
  constructor
  · intro e
    have a : ∀ t, ringPoint z ω t = 0 := by simp [ringPoint,e]
    have w := ring_lock_phase he nz lock (s := π/(2*m)) (by rw [a, a])
    rw [helixPhase, mul_div_cancel₀ _ (by positivity : 2*m ≠ 0), Complex.exp_pi_mul_I] at w
    norm_num at w
  exact phase_integer hω hm (ring_lock_phase he nz lock (ringPoint_period z hω.ne' t))

theorem ringPoint_power (e : 2 * m = n * ω) (t : ℝ) :
    ringPoint z ω t ^ n * helixPhase (2*m) t = z^n := by
  rw [ringPoint, mul_pow, helixPhase_pow, mul_neg, helixPhase_neg, e, mul_assoc,
    inv_mul_cancel₀ (helixPhase_ne _ _), mul_one]

theorem ring_polynomial_iff (hω : 0 < ω) (hne : z ≠ 0) (e : 2 * m = n * ω)
    (ε : ℂ) :
    (∀ t, p'.eval (ringPoint z ω t) * helixPhase (2 * m) t = ε * p.eval (ringPoint z ω t)) ↔
    p' = C (ε / z ^ n) * (X ^ n * p) := by
  have a := pow_ne_zero n hne
  have b (t : ℝ) :
      (C (ε / z ^ n) * (X ^ n * p)).eval (ringPoint z ω t) *
        helixPhase (2*m) t = ε * p.eval (ringPoint z ω t) := by
    rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X]
    calc
      _ = ε / z^n * (ringPoint z ω t ^ n * helixPhase (2*m) t) *
          p.eval (ringPoint z ω t) := by ring
      _ = _ := by rw [ringPoint_power e, div_mul_cancel₀ _ a]
  constructor
  · intro lock
    apply Polynomial.eq_of_infinite_eval_eq
    apply (ringPoint_infinite hω hne).mono
    rintro _ ⟨t,rfl⟩
    exact mul_right_cancel₀ (helixPhase_ne _ _) ((lock t).trans (b t).symm)
  rintro rfl
  exact b

end Zitter.SelfField
