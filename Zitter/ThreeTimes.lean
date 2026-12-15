/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CorrelationTime

/-!
# Three snapshots with incommensurate time gaps

Two frequency candidates matching one cosine differ by a winding,
possibly after reflection. Among three edges at least two agree in
their sign choice. Any two edges generate both time gaps. This is
exact identifiability, with no assertion of stability at finite precision.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

private theorem no_common_turn {u v z : ℝ} (hu : u ≠ 0) (hi : Irrational (v / u))
    (p : ∃ k : ℤ, z * u = k * π) (q : ∃ k : ℤ, z * v = k * π) : z = 0 := by
  obtain ⟨k, p⟩ := p
  obtain ⟨l, q⟩ := q
  by_contra hz
  have hk : (k : ℝ) ≠ 0 := fun e => (mul_ne_zero hz hu) (p.trans (by rw [e, zero_mul]))
  apply hi.ne_rational l k
  rw [div_eq_div_iff hu hk]
  apply mul_right_cancel₀ pi_pos.ne'
  linear_combination u*q - v*p

/-- All three pairwise cosines at times 0,u,v suffice to recover
the absolute frequency if v / u is irrational. -/
theorem frequency_three_times {u v n : ℝ} (hu : u ≠ 0) (hi : Irrational (v / u))
    (e₁ : cos (2 * m * u) = cos (2 * n * u))
    (e₂ : cos (2 * m * v) = cos (2 * n * v))
    (e₃ : cos (2 * m * (v - u)) = cos (2 * n * (v - u))) : n = m ∨ n = -m := by
  let R := fun z t : ℝ => ∃ k : ℤ, z * t = k * π
  have H {s : ℝ} (e : cos (2 * m * s) = cos (2 * n * s)) : R (n - m) s ∨ R (n + m) s := by
    obtain ⟨k, p | p⟩ := cos_eq_cos_iff.mp e
    · exact .inl ⟨k, by linear_combination p/2⟩
    exact .inr ⟨k, by linear_combination p/2⟩
  have zero (z : ℝ) (h : R z u ∧ R z v ∨ R z u ∧ R z (v - u) ∨ R z v ∧ R z (v - u)) :
      z = 0 := by
    rcases h with ⟨p,q⟩ | ⟨⟨k,p⟩,⟨l,q⟩⟩ | ⟨⟨k,p⟩,⟨l,q⟩⟩
    · exact no_common_turn hu hi p q
    · refine no_common_turn hu hi ⟨k,p⟩ ⟨k+l,?_⟩
      push_cast
      linear_combination p + q
    refine no_common_turn hu hi ⟨k-l,?_⟩ ⟨k,p⟩
    push_cast
    linear_combination p - q
  have p := H e₁
  have q := H e₂
  have h := H e₃
  have a := zero (n - m)
  have b := zero (n + m)
  rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg]
  rcases p with p|p <;> rcases q with q|q
  · exact .inl (a (.inl ⟨p,q⟩))
  · exact h.elim (fun k => .inl (a (.inr (.inl ⟨p,k⟩)))) (fun k => .inr (b (.inr (.inr ⟨q,k⟩))))
  · exact h.elim (fun k => .inl (a (.inr (.inr ⟨q,k⟩)))) (fun k => .inr (b (.inr (.inl ⟨p,k⟩))))
  exact .inr (b (.inl ⟨p,q⟩))

/-- Two possibly different shapes, fields or length scales are allowed.
Only their three correlations at the stated times need match. -/
theorem correlation_three_times {C D : ℝ → ℝ → ℝ} {u v n : ℝ}
    (hu : u ≠ 0) (hi : Irrational (v / u)) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (p : ∀ t r, C t r = cos (2 * m * (t - r)))
    (q : ∀ t r, D t r = cos (2 * n * (t - r)))
    (e₁ : C u 0 = D u 0) (e₂ : C v 0 = D v 0) (e₃ : C v u = D v u) : m = n := by
  simp only [p, q, sub_zero] at e₁ e₂ e₃
  rcases frequency_three_times hu hi e₁ e₂ e₃ with h | h <;> linarith

theorem irrational_schedule {u : ℝ} (hu : u ≠ 0) : Irrational (√2 * u / u) := by
  rw [mul_div_cancel_right₀ _ hu]
  exact irrational_sqrt_two

end Zitter.SelfField
