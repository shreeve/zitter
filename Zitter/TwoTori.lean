/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeightShape

/-!
# Exactly two tori can hide a lower winding beside the highest

At fixed degree k, compare any lower winding n with k itself.
The two allowable moduli are the two ways to share an end exponent.
For a fixed modulus at most one lower winding can agree with k.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}

theorem ringWeight_ends (hn : 0 < n) (hz : z ≠ 0) :
    (∃ i : ℕ, i + n ≤ k ∧
      ringWeight k i z + ringWeight k (i+n) z = ringWeight k 0 z + ringWeight k k z) →
    ringWeight k n z = ringWeight k k z ∨ ringWeight k 0 z = ringWeight k (k-n) z := by
  rintro ⟨i,h,w⟩
  by_cases a : i = 0
  · rw [a,zero_add] at w
    exact Or.inl (add_left_cancel w)
  by_cases b : i+n = k
  · rw [b] at w
    rw [show k-n = i by omega]
    exact Or.inr (add_right_cancel w).symm
  have u := ringWeight_half (Nat.pos_of_ne_zero a) (show i < k by omega) hz
  have v := ringWeight_half (show 0 < i+n by omega) (lt_of_le_of_ne h b) hz
  have y := ringWeight_pos (Nat.zero_le k) hz
  have d := ringWeight_pos (le_refl k) hz
  rcases le_total (ringWeight k 0 z) (ringWeight k k z) with e|e
  · rw [max_eq_right e] at u v
    linarith
  rw [max_eq_left e] at u v
  linarith

theorem top_match_ends (hm : 0 < m) (hM : 0 < M) (hω : 0 < ω) (hz : z ≠ 0)
    (hq : q ≠ 0) (hg : |g| = 3 + 2 * k) (f : 2 * m = n * ω) (f' : 2 * M = k * ω)
    (hn : 0 < n) (hk : n < k) :
    (∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ z ω) ↔
      ringWeight k n z = ringWeight k k z ∨ ringWeight k 0 z = ringWeight k (k-n) z := by
  rw [top_winding_match_iff hm hM hω hz hq hg f f']
  refine ⟨ringWeight_ends hn hz,?_⟩
  rintro (w|w)
  · exact ⟨0,by omega,by rw [zero_add,w]⟩
  exact ⟨k-n,by omega,by rw [Nat.sub_add_cancel hk.le,w]⟩

private theorem ends_order (hn : 0 < n) (hk : n < k) (hz : z ≠ 0) :
    (ringWeight k n z = ringWeight k k z → ringWeight k k z < ringWeight k 0 z) ∧
    (ringWeight k 0 z = ringWeight k (k-n) z → ringWeight k 0 z < ringWeight k k z) := by
  have u := ringWeight_half hn hk hz
  have v := ringWeight_half (show 0 < k-n by omega) (show k-n < k by omega) hz
  have y := ringWeight_pos (Nat.zero_le k) hz
  have d := ringWeight_pos (le_refl k) hz
  constructor
  · intro e
    rcases lt_max_iff.mp u with h|h <;> linarith
  intro e
  rcases lt_max_iff.mp v with h|h <;> linarith

private theorem ringWeight_radius (hi : i < j) (hj : j ≤ k) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, z ≠ 0 →
      (ringWeight k i z = ringWeight k j z ↔ ‖z‖ = r) := by
  obtain ⟨r,⟨p,h⟩,u⟩ := ringWeight_unique hi hj
  refine ⟨r,p,fun z hz => ?_⟩
  have e (l) : ringWeight k l ↑‖z‖ = ringWeight k l z := by
    simp [ringWeight]
  constructor
  · intro w
    exact u _ ⟨norm_pos_iff.mpr hz,by rw [e,e,w]⟩
  intro b
  rw [← e i,← e j,b,h]

/-- Exactly two distinct positive chart radii for the comparison
with the highest winding. Neither depends on m or on q. -/
theorem two_tori (hn : 0 < n) (hk : n < k) :
    ∃ R S : ℝ, 0 < R ∧ 0 < S ∧ R ≠ S ∧
      ∀ {q g m M ω : ℝ}, 0 < m → 0 < M → 0 < ω → q ≠ 0 →
      |g| = 3 + 2*k → 2*m = n*ω → 2*M = k*ω → ∀ z : ℂ,
      (∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ z ω) ↔
        ‖z‖ = R ∨ ‖z‖ = S := by
  obtain ⟨R,p,b⟩ := ringWeight_radius hk le_rfl
  obtain ⟨S,l,c⟩ := ringWeight_radius (show 0 < k-n by omega) (Nat.sub_le k n)
  have e : R ≠ S := by
    intro a
    have d : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
    have u : ‖(R:ℂ)‖ = R := by simp [abs_of_pos p]
    obtain ⟨x,y⟩ := ends_order hn hk d
    exact (x ((b _ d).mpr u)).not_ge (y ((c _ d).mpr (u.trans a))).le
  refine ⟨R,S,p,l,e,fun {q g m M ω} hm hM hω hq hg f f' z => ?_⟩
  by_cases hz : z = 0
  · have d : m < M := by
      have h : (n:ℝ) < k := by exact_mod_cast hk
      linarith only [f,f',mul_lt_mul_of_pos_right h hω]
    constructor
    · rintro ⟨ψ,φ,v,w,y⟩
      exact False.elim ((y.winding hm d hω v w).2.1 hz)
    rw [hz,norm_zero]
    rintro (a|a) <;> linarith
  rw [top_match_ends hm hM hω hz hq hg f f' hn hk,b _ hz,c _ hz]

private theorem no_two_ends (hi : 0 < i) (hij : i < j) (hj : j < k) (hz : z ≠ 0)
    (a : ringWeight k i z = ringWeight k k z ∨ ringWeight k 0 z = ringWeight k (k - i) z)
    (b : ringWeight k j z = ringWeight k k z ∨ ringWeight k 0 z = ringWeight k (k - j) z) :
    False := by
  obtain ⟨u,v⟩ := ends_order hi (hij.trans hj) hz
  obtain ⟨w,y⟩ := ends_order (hi.trans hij) hj hz
  rcases a with a|a <;> rcases b with b|b
  · have p := ringWeight_interior hij hj le_rfl hz
    rw [a,b,max_self] at p
    exact lt_irrefl _ p
  · exact (u a).not_ge (y b).le
  · exact (v a).not_ge (w b).le
  have p := ringWeight_interior (show 0 < k - j by omega) (show k - j < k - i by omega)
    (Nat.sub_le k i) hz
  rw [← a,← b,max_self] at p
  exact lt_irrefl _ p

/-- With the highest winding present, even one travelling density
detector cannot have three distinct candidate masses. All three
waves must flash on that path. -/
theorem no_top_triple {ψ₁ ψ₂ ψ₃ : Spinor} {m₁ m₂ m₃ : ℝ} {γ : ℝ → Spacetime}
    (hi : 0 < i) (hij : i < j) (hj : j < k) (hω : 0 < ω) (hz : z ≠ 0)
    (hg : |g| = 3 + 2 * k) (f : 2 * m₁ = i * ω) (f' : 2 * m₂ = j * ω) (f'' : 2 * m₃ = k * ω)
    (h : UnitHopfMode q g m₁ ψ₁) (h' : UnitHopfMode q g m₂ ψ₂) (h'' : UnitHopfMode q g m₃ ψ₃)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (spots : ∀ t, NullAt ψ₁ (γ t) ∧ NullAt ψ₂ (γ t) ∧ NullAt ψ₃ (γ t))
    (match₁ : ∀ t, waveCurrent (ψ₁ (γ t)) 0 = waveCurrent (ψ₃ (γ t)) 0)
    (match₂ : ∀ t, waveCurrent (ψ₂ (γ t)) 0 = waveCurrent (ψ₃ (γ t)) 0) : False := by
  have p := hi.trans hij
  have r := p.trans hj
  have m : 0 < m₁ := by linarith [show (0:ℝ) < i * ω by positivity]
  have M : 0 < m₂ := by linarith [show (0:ℝ) < j * ω by positivity]
  have v : 0 < m₃ := by linarith [show (0:ℝ) < k * ω by positivity]
  apply no_two_ends hi hij hj hz
  · exact ringWeight_ends hi hz (top_winding_compare m v hω hz hg f f'' h h'' path
      (fun t => ⟨(spots t).1,(spots t).2.2,match₁ t⟩))
  exact ringWeight_ends p hz (top_winding_compare M v hω hz hg f' f'' h' h'' path
    (fun t => ⟨(spots t).2.1,(spots t).2.2,match₂ t⟩))

end Zitter.SelfField
