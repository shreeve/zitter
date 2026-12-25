/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaSeparate

/-!
# Both strict inequalities for the critical lengths
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem Cloud.parity (h : Cloud z B C) (hk : 1 ≤ k) (n : ℕ) :
    lengthAt B (-k) (n + 1) < lengthAt B k n := by
  have j : -k ≤ -1 ∨ 1 ≤ -k := .inl (neg_le_neg hk)
  have p := h.positive j (n + 1)
  have v := h.electric p
  refine lt_of_le_of_ne (h.lower (.inr hk) ?_) ?_
  · rintro ⟨e,F,f⟩
    obtain ⟨E,_,G,g⟩ := lower_parity v (h.fall p) (h.drop p) hk f
    exact (lt_irrefl _) ((h.binds j p (n + 1)).mp ⟨E,G,g⟩)
  intro i
  have f := h.edge (.inr hk) n
  rw [← i] at f
  exact separated_parity hk v (h.fall p) (h.drop p) f (h.edge j (n + 1))

theorem Cloud.spin (h : Cloud z B C) (hk : 1 ≤ k) (n : ℕ) :
    lengthAt B k n < lengthAt B (-(k + 1)) n := by
  have j : -(k + 1) ≤ -1 ∨ 1 ≤ -(k + 1) := .inl (by linarith only [hk])
  have p := h.positive (.inr hk) n
  have v := h.electric p
  refine lt_of_le_of_ne (h.lower j ?_) ?_
  · rintro ⟨e,F,f⟩
    obtain ⟨E,_,G,g⟩ := lower_spin v ⟨1,one_pos,h.live p one_pos⟩ hk f
    exact (lt_irrefl _) ((h.binds (.inr hk) p n).mp ⟨E,G,g⟩)
  intro i
  have g := h.edge j n
  rw [← i] at g
  exact separated_spin hk v (fun _ hr => h.live p hr) (h.edge (.inr hk) n) g

end Zitter.BoundElectron.Parity
