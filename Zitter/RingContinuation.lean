/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingSpot

/-!
# Continuation from accumulating lightlike events

Along the test circle the two possible relations between the
polynomials are analytic. At least one holds on a set with a
limit point. That relation then holds for every real time.
At a later common zero the algebraic relation persists but the
current at that point does not count as a spot.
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

theorem ringPoint_infinite (hω : 0 < ω) (h : z ≠ 0) :
    (Set.range (ringPoint z ω)).Infinite := by
  have c : Continuous (ringPoint z ω) := continuous_iff_continuousAt.mpr
    fun x => (ringPoint_analytic z ω x (mem_univ _)).continuousAt
  apply (isPreconnected_range c).infinite_of_nontrivial
  refine ⟨_,⟨0,rfl⟩,_,⟨π/ω,rfl⟩,?_⟩
  rw [ringPoint_zero, ringPoint, helixPhase_neg, helixPhase, mul_div_cancel₀ _ hω.ne',
    Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  intro e
  exact h (by linear_combination e/2)

theorem ring_continuation
    (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (spots : ∃ᶠ t in 𝓝[≠] s, NullAt (hopfPair k p p' m) (γ t)) :
    (∃ t, p.eval (ringPoint z ω t) ≠ 0) ∧
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t, p'.eval (ringPoint z ω t) * helixPhase (2 * m) t = ε * p.eval (ringPoint z ω t) := by
  let A := fun t => p.eval (ringPoint z ω t)
  let B := fun t => p'.eval (ringPoint z ω t) * helixPhase (2 * m) t
  have h : ∃ᶠ t in 𝓝[≠] s, A t ≠ 0 ∧ (B t = A t ∨ B t = -A t) :=
    spots.mono fun t v => (hopfPair_spot hp hr path m t).mp v
  have a : AnalyticOnNhd ℝ A univ := ring_eval_analytic _ _ _
  have b : AnalyticOnNhd ℝ B univ :=
    (ring_eval_analytic z ω p').mul (helixPhase_analytic _)
  refine ⟨(h.mono fun _ u => u.1).exists,?_⟩
  rcases frequently_or_distrib.mp (h.mono fun _ u => u.2) with w|w
  · have e := b.eq_of_frequently_eq a w
    exact ⟨1,.inl rfl,fun t => (congrFun e t).trans (one_mul _).symm⟩
  have e := b.eq_of_frequently_eq a.neg w
  exact ⟨-1,.inr rfl,fun t => (congrFun e t).trans (neg_one_mul _).symm⟩

theorem ring_lock_nonzero {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (nz : p.eval (ringPoint z ω t) ≠ 0)
    (lock : ∀ t, p'.eval (ringPoint z ω t) * helixPhase (2 * m) t = ε * p.eval (ringPoint z ω t)) :
    p'.eval (ringPoint z ω t) ≠ 0 := by
  have d : ε ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  exact left_ne_zero_of_mul ((lock t).trans_ne (mul_ne_zero d nz))

theorem ring_lock_phase {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (nz : p.eval (ringPoint z ω t) ≠ 0)
    (lock : ∀ t, p'.eval (ringPoint z ω t) * helixPhase (2 * m) t = ε * p.eval (ringPoint z ω t))
    (back : ringPoint z ω (t + s) = ringPoint z ω t) :
    helixPhase (2 * m) s = 1 := by
  have e := lock (t + s)
  rw [back,helixPhase_add,← mul_assoc,lock] at e
  apply mul_left_cancel₀ (mul_ne_zero (ring_lock_nonzero he nz lock)
    (helixPhase_ne (2 * m) t))
  rw [lock, mul_one]
  exact e

end Zitter.SelfField
