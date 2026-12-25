/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaOrder

/-!
# Strict length thresholds in angular order
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


/-- Physical angular channels in the principal multiplet m+1.
Even slots are aligned and odd slots have opposite parity. -/
def threshold (B : ℝ → ℝ → ℝ) (m i : ℕ) :=
  lengthAt B (-signedMass (decide (i % 2 = 1)) ((i / 2 : ℕ) + (1 : ℝ))) (m - (i + 1) / 2)

theorem even_threshold (B : ℝ → ℝ → ℝ) (m l : ℕ) :
    threshold B m (2 * l) = lengthAt B (-(l + 1)) (m - l) := by
  rw [threshold,show (2 * l) / 2 = l by omega,show 2 * l % 2 = 0 by omega,
    show (2 * l + 1) / 2 = l by omega]
  rfl

theorem odd_threshold (B : ℝ → ℝ → ℝ) (m l : ℕ) :
    threshold B m (2 * l + 1) = lengthAt B (l + 1) (m - (l + 1)) := by
  rw [threshold,show (2 * l + 1) / 2 = l by omega,show (2 * l + 1) % 2 = 1 by omega,
    show (2 * l + 1 + 1) / 2 = l + 1 by omega]
  simp [signedMass]

theorem Cloud.threshold_pos (v : Cloud z B C) (m i : ℕ) : 0 < threshold B m i := by
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · rw [even_threshold]
    exact v.positive (.inl (neg_le_neg (next_index l))) _
  · rw [odd_threshold]
    exact v.positive (.inr (next_index l)) _

theorem Cloud.threshold_step (v : Cloud z B C) (h : i < 2 * m) :
    threshold B m i < threshold B m (i + 1) := by
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · rw [even_threshold,odd_threshold,show m - l = m - (l + 1) + 1 by omega]
    exact v.parity (next_index l) _
  rw [odd_threshold,show 2 * l + 1 + 1 = 2 * (l + 1) by omega,even_threshold,
    Nat.cast_add,Nat.cast_one]
  exact v.spin (next_index l) _

theorem Cloud.threshold_order (v : Cloud z B C) (m : ℕ) :
    StrictMono (fun i : Fin (2 * m + 1) => threshold B m i) :=
  Fin.strictMono_iff_lt_succ.mpr (fun i => v.threshold_step i.isLt)

theorem Cloud.entry_binds (v : Cloud z B C) (hr : 0 < r) (m i : ℕ) :
    (∃ e, Entry m i (B r) e) ↔ threshold B m i < r := by
  have w := v.electric hr
  obtain ⟨l,rfl|rfl⟩ : ∃ l : ℕ, i = 2 * l ∨ i = 2 * l + 1 := ⟨i / 2,by omega⟩
  · simp_rw [even_entry,even_threshold,w.aligned]
    exact v.binds (.inl (neg_le_neg (next_index l))) hr _
  simp_rw [odd_entry,odd_threshold,w.opposed]
  exact v.binds (.inr (next_index l)) hr _

end Zitter.BoundElectron.Parity
