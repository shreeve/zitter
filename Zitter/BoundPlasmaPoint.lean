/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaShort

/-!
# A unique positive critical length for every radial and angular label
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


/-- Threshold as an infimum over the *open* gap spectrum. -/
def lengthAt (B : ℝ → ℝ → ℝ) (k : ℝ) (n : ℕ) :=
  sInf {d | 0 < d ∧ Binds k n (B d)}

theorem Cloud.lower (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k)
    (w : ¬ Binds k n (B d)) : d ≤ lengthAt B k n := by
  unfold lengthAt
  refine le_csInf ?_ ?_
  · exact h.large hk n
  intro x hx
  exact le_of_not_gt (fun i => w (h.more hk hx.1 i.le hx.2))

theorem Cloud.positive (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    0 < lengthAt B k n := by
  obtain ⟨d,hd,i⟩ := h.small hk
  exact hd.trans_le (h.lower hk (i n))

theorem Cloud.binds (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (hd : 0 < d) (n : ℕ) :
    Binds k n (B d) ↔ lengthAt B k n < d := by
  constructor
  · intro i
    obtain ⟨b,hb,l,w⟩ := h.nearby hk hd i
    exact lt_of_le_of_lt (csInf_le ⟨0,fun _ hx => hx.1.le⟩
      (show b ∈ {y | 0 < y ∧ Binds k n (B y)} from ⟨hb,w⟩)) l
  exact fun i => Classical.byContradiction fun j => i.not_ge (h.lower hk j)

/-- The regular threshold shot never exceeds the free exterior
angle on the critical profile, even when the field is nonzero
at every finite radius. -/
theorem Cloud.upper (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) (hr : 0 < r) :
    trial k 1 (B (lengthAt B k n)) r ≤ target k n r := by
  have hd := h.positive hk n
  by_contra! i
  exact (lt_irrefl _) ((h.binds hk hd n).mp (((h.electric hd).test hk n).mpr ⟨r,hr,i⟩))

end Zitter.BoundElectron.Parity
