/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingProfile

/-!
# Comparing a general rotating solution with the highest winding

A single travelling detector suffices for necessity. It only has to
match density while both columns have nonzero lightlike current.
For sufficiency we match the entire current on the moving field line
and the density on the whole torus.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}
variable {p p' : Polynomial ℂ} {γ : ℝ → Spacetime}

theorem top_winding_compare (hm : 0 < m) (hM : 0 < M) (hω : 0 < ω) (hz : z ≠ 0)
    (hg : |g| = 3 + 2 * k) (f : 2 * m = n * ω) (f' : 2 * M = k * ω)
    (h : UnitHopfMode q g m ψ) (h' : UnitHopfMode q g M φ)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (spots : ∀ t, NullAt ψ (γ t) ∧ NullAt φ (γ t) ∧
      waveCurrent (ψ (γ t)) 0 = waveCurrent (φ (γ t)) 0) :
    ∃ i : ℕ, i + n ≤ k ∧
      ringWeight k i z + ringWeight k (i+n) z = ringWeight k 0 z + ringWeight k k z := by
  obtain ⟨p,a,u,d,w⟩ := h.ring_profile hg hm hω f path (fun t => (spots t).1)
  obtain ⟨p',a',_,d',w'⟩ := h'.ring_profile hg hM hω f' path (fun t => (spots t).2.1)
  have e : p'.natDegree = 0 := by omega
  have b : p' = C (p'.coeff 0) := eq_C_of_natDegree_eq_zero e
  have c (t) : ‖p.eval (ringPoint z ω t)‖ = ‖p'.eval z‖ := by
    have j := (spots t).2.2
    rw [d,d',b,eval_C] at j
    rw [b,eval_C]
    have s := lossDen_pos (γ t)
    have y := norm_pos_iff.mpr (pow_ne_zero k (path t).2.1)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (mul_right_cancel₀ (by positivity) j)
  have y : ‖p.eval z‖ = ‖p'.eval z‖ := by simpa only [ringPoint_zero] using c 0
  obtain ⟨v,_,b'⟩ := ring_constant_modulus hω hz u (fun t => (c t).trans y.symm)
  have l := w' (p'.coeff 0) (by rw [e,pow_zero,mul_one];exact b)
  rw [e,zero_add,← y] at l
  exact ⟨_,a,mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr u))
    ((w v b').trans l.symm)⟩

theorem top_winding_match_iff (hm : 0 < m) (hM : 0 < M) (hω : 0 < ω) (hz : z ≠ 0)
    (hq : q ≠ 0) (hg : |g| = 3 + 2 * k) (f : 2 * m = n * ω) (f' : 2 * M = k * ω) :
    (∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ z ω) ↔
      ∃ i : ℕ, i + n ≤ k ∧
        ringWeight k i z + ringWeight k (i+n) z = ringWeight k 0 z + ringWeight k k z := by
  constructor
  · rintro ⟨ψ,φ,h,h',v⟩
    exact top_winding_compare hm hM hω hz hg f f' h h'
      (γ := fun t => hopfChart t (ringPoint z ω t))
      (fun _ => ⟨rfl,hopfChart_off_axis _ _,hopfRatio_chart _ _⟩)
      (fun t => ⟨(v.chart t).1,(v.chart t).2.1,congrFun (v.chart t).2.2 0⟩)
  rintro ⟨i,a,w⟩
  exact fibre_match_powers (by omega : i ≤ k) a (Nat.zero_le _) le_rfl hq hz
    (by push_cast;rw [f];ring) (by simpa using f') hg w

private theorem seven_weight_rule (hz : z ≠ 0) :
    (∃ i : ℕ, i + 1 ≤ 2 ∧
      ringWeight 2 i z + ringWeight 2 (i+1) z = ringWeight 2 0 z + ringWeight 2 2 z) ↔
      ‖z‖ ^ 2 = 4 ∨ ‖z‖ ^ 2 = 2/3 := by
  obtain ⟨u,v⟩ := ringWeight_seven hz
  constructor
  · rintro ⟨i,a,w⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact .inl (u.mp (add_left_cancel w))
    exact .inr (v.mp (add_right_cancel w).symm)
  rintro (h|h)
  · exact ⟨0,by decide,congrArg (ringWeight 2 0 z + ·) (u.mpr h)⟩
  exact ⟨1,by decide,congrArg (· + ringWeight 2 2 z) (v.mpr h).symm⟩

/-- Complete classification at |g| = 7, allowing both signs and
arbitrary mixtures in the zero-mode space. -/
theorem seven_match_iff (hm : 0 < m) (hq : q ≠ 0) (hg : |g| = 7) (z : ℂ) :
    (∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g (2*m) φ ∧ FibreMatch ψ φ z (2*m)) ↔
      ‖z‖ ^ 2 = 4 ∨ ‖z‖ ^ 2 = 2/3 := by
  refine ⟨?_,fun h => matched_seven hq hg h m⟩
  rintro ⟨ψ,φ,h,h',v⟩
  obtain ⟨_,hz,_⟩ := v.winding hm (by linarith) (by positivity) h h'
  have b : |g| = 3 + 2 * (2:ℕ) := by norm_num; linarith
  exact (seven_weight_rule hz).mp
    ((top_winding_match_iff hm (M:=2*m) (by positivity) (ω:=2*m) (by positivity)
      hz hq b (n:=1) (by simp) (by norm_num)).mp ⟨ψ,φ,h,h',v⟩)

end Zitter.SelfField
