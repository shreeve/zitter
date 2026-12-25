/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertFinal
import Zitter.BoundCertPartition

/-!
# From integer lists to a rigorous bound on the critical length
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


/-- The four polynomials and two lists of breakpoints are found by
an untrusted search. Breakpoints are given in units of 1/256. -/
structure Witness where
  p : Pol
  q : Pol
  num : Pol
  den : Pol
  nodes : List (ℤ × ℤ)
  cuts : List ℤ

def verify (c : Witness) (s k M w L t j : ℤ) (n : ℕ) : Bool :=
  (startCheck k c.p c.q && decide (c.nodes.length = n) && zones c.p c.q 256 0 j c.nodes) &&
  (expCheck s c.num c.den &&
    sections (residual s k M w L c.p c.q c.num c.den) 256 0 c.cuts) &&
  endCheck s L t j c.p c.q

variable {c₀ : Witness} {s₀ k₀ M w₀ L t₀ j₀ : ℤ}

theorem verify_sound (h : verify c₀ s₀ k₀ M w₀ L t₀ j₀ n)
    (l : (L : ℝ) = M * (z * d)) (y : (t₀ : ℝ) = M * a)
    (b : 0 < (M : ℝ)) (u : 0 ≤ (w₀ : ℝ)) (p : 1 / 10 ≤ z ∨ 0 < z ∧ k₀ < 0) (v : z < 1)
    (i : 0 ≤ (s₀ : ℝ) * (M * z ^ 2 - w₀)) (hd : 0 < d) (j : 0 < (j₀ : ℝ)) :
    ∃ H, Envelope k₀ z d s₀ (val c₀.p) (val c₀.q) (val (grad c₀.p)) (val (grad c₀.q)) H ∧
      0 ≤ (s₀ : ℝ) * (H j₀ - rail a n (d * j₀)) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,rfl⟩,h₂⟩,h₃,h₄⟩,h₅⟩ := h
  have q : 0 < z := p.elim (fun e => by linarith only [e]) And.left
  have e := zones_turn h₂ (by norm_num) q
  rw [Int.cast_zero,zero_div] at e
  obtain ⟨_,_,yj,H,hf,hx,g⟩ := e
  refine ⟨H,⟨val_grad _,val_grad _,val_cont _,val_cont _,g,?_,?_⟩,end_sign h₅ yj hx l y b hd j⟩
  · rw [hf.eq_of_nhds,localAngle]
    exact start_sign h₁ p v
  intro x ix
  have c := sections_sign (x := x) h₄ (by norm_num) (by simpa using ix)
  exact residual_sign l b u i h₃ c ix

theorem verify_upper (h : verify c₀ 1 k₀ M w₀ L t₀ j₀ n)
    (l : (L : ℝ) = M * δ) (y : (t₀ : ℝ) = M * freeScale k₀)
    (b : 0 < (M : ℝ)) (u : 0 ≤ (w₀ : ℝ)) (p : 1 / 10 ≤ z ∨ 0 < z ∧ k₀ < 0) (v : z < 1)
    (i : (w₀ : ℝ) ≤ M * z ^ 2) (f : 0 < δ) (j : 0 < (j₀ : ℝ))
    (hk : (k₀ : ℝ) ≤ -1 ∨ 1 ≤ (k₀ : ℝ)) :
    z * lengthAt (debye z) k₀ n < δ := by
  have q : 0 < z := p.elim (fun e => by linarith only [e]) And.left
  have hd := div_pos f q
  obtain ⟨H,e,r⟩ := verify_sound (d := δ / z) h
    (by rwa [mul_div_cancel₀ _ q.ne']) y b u p v (by simpa using sub_nonneg.mpr i) hd j
  rw [Int.cast_one] at e r
  rw [one_mul,sub_nonneg] at r
  rw [← lt_div_iff₀' q,← (debye_cloud q v).binds hk hd]
  exact e.binds q v hd hk j r

theorem verify_binding (h : verify c₀ 1 k₀ M w₀ L t₀ j₀ n)
    (l : (L : ℝ) = M * δ) (y : (t₀ : ℝ) = M * freeScale k₀)
    (b : 0 < (M : ℝ)) (u : 0 ≤ (w₀ : ℝ)) (p : 1 / 10 ≤ z) (v : z < 1)
    (i : (w₀ : ℝ) ≤ M * z ^ 2) (f : 0 < δ) (j : 0 < (j₀ : ℝ))
    (hk : (k₀ : ℝ) ≤ -1 ∨ 1 ≤ (k₀ : ℝ)) :
    z * lengthAt (debye z) k₀ n < δ :=
  verify_upper h l y b u (.inl p) v i f j hk

theorem verify_absence (h : verify c₀ (-1) k₀ M w₀ L t₀ j₀ n)
    (l : (L : ℝ) = M * δ) (y : (t₀ : ℝ) = M * a)
    (b : 0 < (M : ℝ)) (u : 0 ≤ (w₀ : ℝ)) (p : 1 / 10 ≤ z) (v : z < 1)
    (i : M * z ^ 2 ≤ (w₀ : ℝ)) (f : 0 < δ) (j : 0 < (j₀ : ℝ))
    (hk : (k₀ : ℝ) ≤ -1 ∨ 1 ≤ (k₀ : ℝ))
    (s : |a| ≤ δ * j₀) (m : 0 < margin k₀ a) (t : 8 * δ ≤ margin k₀ a * j₀) :
    δ ≤ z * lengthAt (debye z) k₀ n := by
  have q : 0 < z := by linarith only [p]
  have hd := div_pos f q
  obtain ⟨H,e,r⟩ := verify_sound (d := δ / z) h
    (by rwa [mul_div_cancel₀ _ q.ne']) y b u (.inl p) v (by simpa using sub_nonpos.mpr i) hd j
  rw [Int.cast_neg,Int.cast_one] at e r
  rw [neg_one_mul,neg_nonneg,sub_nonpos] at r
  rw [← div_le_iff₀' q]
  apply (debye_cloud q v).lower hk
  have g : δ ≤ δ / z := (le_div_iff₀' q).mpr (by
    exact mul_le_of_le_one_left f.le v.le)
  exact e.excludes q v hd hk j r (s.trans (mul_le_mul_of_nonneg_right g j.le))
    m (by rwa [mul_div_cancel₀ _ q.ne'])

end Cert

end Zitter.BoundElectron.Parity
