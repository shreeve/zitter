/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingWinding

/-!
# Which polynomial pairs give a rotating lightlike pattern?

Accumulation alone forces an integer frequency ratio bounded
by the degree, together with an exact polynomial identity.
The converse uses the additional no-node condition on the
test circle and does not impose spherical density.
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

theorem ring_degree {ε : ℂ} (he : ε = 1 ∨ ε = -1) (hne : z ≠ 0)
    (hp : p ≠ 0) (e : p' = C (ε / z ^ n) * (X ^ n * p)) :
    p'.natDegree = p.natDegree + n := by
  have d : ε ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have b := pow_ne_zero n hne
  rw [e,natDegree_C_mul (div_ne_zero d b),natDegree_mul (pow_ne_zero _ X_ne_zero) hp,
    natDegree_X_pow, Nat.add_comm]

theorem ring_necessary (hm : 0 < m)
    (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ t in 𝓝[≠] s, NullAt (hopfPair k p p' m) (γ t)) :
    z ≠ 0 ∧ ∃ (n : ℕ) (ε : ℂ), 0 < n ∧ n ≤ k ∧ 2*m = n*ω ∧
      (ε = 1 ∨ ε = -1) ∧ p.natDegree + n ≤ k ∧
      p' = C (ε / z ^ n) * (X ^ n * p) := by
  obtain ⟨⟨t,nz⟩,ε,d,b⟩ := ring_continuation hp hr path spots
  obtain ⟨v,n,c,e⟩ := ring_lock_winding hm hω d nz b
  have w := (ring_polynomial_iff hω v e ε).mp b
  have a : p ≠ 0 := by intro z; rw [z,eval_zero] at nz; exact nz rfl
  have q := (ring_degree d v a w).symm.trans_le hr
  exact ⟨v,n,ε,c,by omega,e,d,q,w⟩

theorem ring_sufficient (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    {ε : ℂ} (he : ε = 1 ∨ ε = -1) (hω : 0 < ω) (hne : z ≠ 0)
    (e : 2 * m = n * ω) (w : p' = C (ε / z ^ n) * (X ^ n * p))
    (nonzero : ∀ t, p.eval (ringPoint z ω t) ≠ 0) :
    ∀ t, NullAt (hopfPair k p p' m) (γ t) := by
  have b := (ring_polynomial_iff hω hne e ε).mpr w
  refine fun t => (hopfPair_spot hp hr path m t).mpr ⟨nonzero t,?_⟩
  rcases he with rfl|rfl
  · exact .inl ((b t).trans (one_mul _))
  exact .inr ((b t).trans (neg_one_mul _))

theorem hopfPair_orbit_iff (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hm : 0 < m) :
    (0 < ω ∧ ∀ t, NullAt (hopfPair k p p' m) (γ t)) ↔
      0 < ω ∧ (∀ t, p.eval (ringPoint z ω t) ≠ 0) ∧
      z ≠ 0 ∧ ∃ (n : ℕ) (ε : ℂ), 0 < n ∧ n ≤ k ∧ 2*m = n*ω ∧
        (ε = 1 ∨ ε = -1) ∧ p.natDegree + n ≤ k ∧
        p' = C (ε / z ^ n) * (X ^ n * p) := by
  constructor
  · rintro ⟨h,d⟩
    exact ⟨h,fun t => ((hopfPair_spot hp hr path m t).mp (d t)).1,
      ring_necessary hm hp hr path h (s := 0) (Eventually.of_forall d).frequently⟩
  rintro ⟨h,a,b,_,_,_,_,e,k,_,w⟩
  exact ⟨h,ring_sufficient hp hr path k h b e w a⟩

theorem hopfPair_null_helix_iff (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (hm : 0 < m) :
    NullHelix (hopfPair k p p' m) ω ↔
      0 < ω ∧ (∀ t, p.eval (ringPoint (ringRatio ω) ω t) ≠ 0) ∧
      ω ≠ 1 ∧ ∃ (n : ℕ) (ε : ℂ), 0 < n ∧ n ≤ k ∧ 2*m = n*ω ∧
      (ε = 1 ∨ ε = -1) ∧ p.natDegree + n ≤ k ∧
      p' = C (ε / (↑(ringRatio ω) : ℂ) ^ n) * (X ^ n * p) := by
  by_cases h : 0 < ω
  · have e := hopfPair_orbit_iff hp hr (zitter_projection h.ne') hm
    rw [ne_eq, Complex.ofReal_eq_zero, ringRatio_zero_iff h] at e
    exact e
  simp [NullHelix,h]

theorem ring_degree_examples :
    ¬NullHelix (hopfPair 0 1 1 1) 2 ∧ ¬NullHelix (hopfPair 1 1 X (1/2)) 1 := by
  constructor
  · intro h
    obtain ⟨_,_,_,n,_,a,b,_⟩ :=
      (hopfPair_null_helix_iff (by simp) (by simp) zero_lt_one).mp h
    omega
  intro h
  exact ((hopfPair_null_helix_iff (by simp) (by simp) (by norm_num : (0:ℝ) < 1/2)).mp h).2.2.1 rfl

end Zitter.SelfField
