/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityLabels

/-!
# Strict ordering of the entire screened multiplet
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


/-- For principal label p+1, i runs from 0 through 2p inclusive.
Even entries are the aligned states, odd entries the anti-aligned ones. -/
def Entry (p i : ℕ) (V : ℝ → ℝ) (e : ℝ) : Prop :=
  StateAt (i / 2) (decide (i % 2 = 1)) (p - (i + 1) / 2) V e

theorem even_entry (p l : ℕ) (V : ℝ → ℝ) (e : ℝ) :
    Entry p (2 * l) V e ↔ StateAt l false (p - l) V e := by
  rw [Entry,show (2 * l) / 2 = l by omega,show 2 * l % 2 = 0 by omega,
    show (2 * l + 1) / 2 = l by omega]
  rfl

theorem odd_entry (p l : ℕ) (V : ℝ → ℝ) (e : ℝ) :
    Entry p (2 * l + 1) V e ↔ StateAt l true (p - (l + 1)) V e := by
  rw [Entry,show (2 * l + 1) / 2 = l by omega,show (2 * l + 1) % 2 = 1 by omega,
    show (2 * l + 1 + 1) / 2 = l + 1 by omega]
  rfl

theorem screened_step (h : μ {0} = 0) (p : 0 < μ.real univ) (j : μ.real univ < z)
    (u : z < 1) {m i : ℕ} (a : i < 2 * m)
    (f : Entry m i (shield z μ) e) (g : Entry m (i + 1) (shield z μ) E) : e < E := by
  obtain ⟨l,t⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  have v := cloud_field h j u
  have w := screened_chain h p j u (next_index l) (m - (l + 1))
  rcases t with t|t
  · subst i
    rw [even_entry,show m - l = m - (l + 1) + 1 by omega] at f
    rw [odd_entry] at g
    rw [← v.negative f,← v.positive g]
    exact w.1
  subst i
  rw [odd_entry] at f
  rw [show 2 * l + 1 + 1 = 2 * (l + 1) by omega,even_entry] at g
  rw [← v.positive f,← v.negative g,Nat.cast_add,Nat.cast_one]
  exact w.2

/-- Every entry in the multiplet exists, is uniquely determined by
the Cartesian problem and node count, and lies strictly below every
later entry. No eigenvalue or differentiable level path is assumed. -/
theorem screened_multiplet (h : μ {0} = 0) (p : 0 < μ.real univ) (j : μ.real univ < z)
    (u : z < 1) (m : ℕ) :
    ∃! E : Fin (2 * m + 1) → ℝ,
      (∀ i : Fin (2 * m + 1), Entry m i (shield z μ) (E i)) ∧ StrictMono E := by
  have v := cloud_field h j u
  have t (i : Fin (2 * m + 1)) : ∃! e, Entry m i (shield z μ) e :=
    v.exists_unique _ _ _
  choose E f using fun i => (t i).exists
  refine ⟨E,⟨f,Fin.strictMono_iff_lt_succ.mpr ?_⟩,?_⟩
  · exact fun i => screened_step h p j u i.isLt (f i.castSucc) (f i.succ)
  intro F g
  exact funext (fun i => (t i).unique (g.1 i) (f i))

end Zitter.BoundElectron.Parity
