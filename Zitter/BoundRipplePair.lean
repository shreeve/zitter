/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRippleSides

/-!
# A nontrivial field invisible to either member of a prescribed doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

/-- Exact equality for arbitrary input shapes satisfying the three
separated support and field hypotheses. All three weights are nonzero.
The charge q is fixed, as are all four endpoints of the intervals. -/
theorem ThreeLobes.tune (h : ThreeLobes ρ a b c d F G H)
    (hk : 1 ≤ k) (p : ρ < q) (u : q + ρ < 1) :
    ∃ w : I × I, w.1 ∈ Ioo (0 : I) 1 ∧ w.2 ∈ Ioo (0 : I) 1 ∧
      let V := point q + ripple F G H w
      IsLeast (channelLevels (-(k + 1)) V) (root (q / (k + 1))) ∧
      IsLeast (channelLevels k V) (channelEnergy (singleShell q 0) k) := by
  let U := fun w => point q + ripple F G H w
  let E := fun w => bandLevel (-(k + 1)) (U w)
  let e := fun w => bandLevel k (U w)
  have v (w : I × I) : ForceBand (q + ρ) (q - ρ) (U w) := (h.field w).band p u
  have b₀ := h.inner.strength
  have qp := b₀.trans p
  have j := le_add_of_nonneg_right (a := q) b₀.le
  have qu := j.trans_lt u
  have hn : 1 ≤ k + 1 := by linarith only [hk]
  have n : -(k + 1) ≤ -1 ∨ 1 ≤ -(k + 1) := Or.inl (neg_le_neg hn)
  have y := (band_point_level n qp qu).trans (circular_point_energy hn qp qu)
  have i : ∃ w : I × I, w.1 ∈ Ioo (0 : I) 1 ∧ w.2 ∈ Ioo (0 : I) 1 ∧
      E w = root (q / (k + 1)) ∧ e w = channelEnergy (singleShell q 0) k := by
    apply tune_two _ _ _ _ (h.continuous n p u) (h.continuous (Or.inr hk) p u) (h.rise n p u)
    · intro x
      rw [← y]
      exact h.bracket n p u x
    · intro t ht eq
      have f := ((v (0,t)).level n).1
      rw [show bandLevel _ _ = _ from eq] at f
      exact ((v (0,t)).one_cross hk qp j ((v _).level (Or.inr hk)).1 f
        (h.ne (0,t) ht.2 q)).2 (h.left t q) (h.agree _ q)
    intro t ht eq
    have f := ((v (1,t)).level n).1
    rw [show bandLevel _ _ = _ from eq] at f
    exact ((v (1,t)).one_cross hk qp j ((v _).level (Or.inr hk)).1 f
      (h.ne (1,t) ht.2 q)).1 (h.right t q)
  obtain ⟨w,x,t,i₁,i₂⟩ := i
  refine ⟨w,x,t,?_⟩
  rw [← i₁,← i₂]
  exact ⟨((v w).level n).1,((v w).level (Or.inr hk)).1⟩

end Zitter.BoundElectron
