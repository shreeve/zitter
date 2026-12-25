/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalSpin

/-!
# A strictly increasing list of critical radii for the principal multiplet
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {m i l : ℕ}

/-- With the entries ordered by angular momentum and parity as in
`Entry`, the only free geometric parameter is the screening radius. -/
def opening (z : ℝ) (m i : ℕ) :=
  critical z (-signedMass (decide (i % 2 = 1)) ((i / 2 : ℕ) + (1 : ℝ))) (m - (i + 1) / 2)

theorem even_opening (z : ℝ) (m l : ℕ) :
    opening z m (2 * l) = critical z (-(l + 1)) (m - l) := by
  rw [opening,show (2 * l) / 2 = l by omega,show 2 * l % 2 = 0 by omega,
    show (2 * l + 1) / 2 = l by omega]
  rfl

theorem odd_opening (z : ℝ) (m l : ℕ) :
    opening z m (2 * l + 1) = critical z (l + 1) (m - (l + 1)) := by
  rw [opening,show (2 * l + 1) / 2 = l by omega,show (2 * l + 1) % 2 = 1 by omega,
    show (2 * l + 1 + 1) / 2 = l + 1 by omega]
  simp [signedMass]

theorem opening_pos (p : 0 < z) (u : z < 1) (m i : ℕ) : 0 < opening z m i := by
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · rw [even_opening]
    exact (critical_spec p u (.inl (neg_le_neg (next_index l))) _).1
  · rw [odd_opening]
    exact (critical_spec p u (.inr (next_index l)) _).1

theorem opening_step (p : 0 < z) (u : z < 1) (h : i < 2 * m) :
    opening z m i < opening z m (i + 1) := by
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · rw [even_opening,odd_opening,show m - l = m - (l + 1) + 1 by omega]
    exact critical_parity p u (next_index l) _
  rw [odd_opening,show 2 * l + 1 + 1 = 2 * (l + 1) by omega,even_opening,
    Nat.cast_add,Nat.cast_one]
  exact critical_spin p u (next_index l) _

theorem opening_order (p : 0 < z) (u : z < 1) (m : ℕ) :
    StrictMono (fun i : Fin (2 * m + 1) => opening z m i) :=
  Fin.strictMono_iff_lt_succ.mpr (fun i => opening_step p u i.isLt)

theorem entry_binds (p : 0 < z) (u : z < 1) (hr : 0 < r) (m i : ℕ) :
    (∃ e, Entry m i (neutral z r) e) ↔ opening z m i < r := by
  have v := neutral_field p u r
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · simp_rw [even_entry,even_opening,v.aligned]
    exact neutral_binds p u (.inl (neg_le_neg (next_index l))) hr _
  simp_rw [odd_entry,odd_opening,v.opposed]
  exact neutral_binds p u (.inr (next_index l)) hr _

end Zitter.BoundElectron.Parity
