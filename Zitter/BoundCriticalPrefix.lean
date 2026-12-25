/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalMultiplet

/-!
# Every initial segment occurs on an open interval of radii
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {m i j d : ℕ}

theorem prefix_interval {f : ℕ → ℝ} (p : ∀ i, 0 < f i)
    (u : ∀ i < 2 * m, f i < f (i + 1)) (hd : d ≤ 2 * m + 1) :
    ∃ a b, 0 ≤ a ∧ a < b ∧
    ∀ i ≤ 2 * m, (i < d → f i ≤ a) ∧ (d ≤ i → b ≤ f i) := by
  have mono {i j} (l : i ≤ j) (b : j ≤ 2 * m) : f i ≤ f j := by
    induction j, l using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (u j (by omega)).le
  cases d with
  | zero =>
    exact ⟨0,_,le_rfl,p 0,fun _ hi =>
      ⟨fun j => False.elim (Nat.not_lt_zero _ j),fun l => mono l hi⟩⟩
  | succ i =>
    rcases (show i ≤ 2 * m by omega).eq_or_lt with h|h
    · exact ⟨_,_,(p i).le,lt_add_one _,fun j hj =>
        ⟨fun l => mono (by omega) h.le,fun l => by omega⟩⟩
    exact ⟨_,_,(p i).le,u i h,fun j hj =>
      ⟨fun l => mono (by omega) h.le,fun l => mono l hj⟩⟩

/-- For a fixed coupling and principal shell m+1, *each* possible
number of survivors occurs on an open interval of radii. Here the
surviving states are actual gap solutions of the Cartesian Dirac
equation with the prescribed parity, integrability and node count. -/
theorem every_prefix (p : 0 < z) (u : z < 1) (m : ℕ) (hd : d ≤ 2 * m + 1) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ ∀ r ∈ Ioo a b, ∀ i ≤ 2 * m,
      (∃! e, Entry m i (neutral z r) e) ↔ i < d := by
  obtain ⟨a,b,i,j,w⟩ := prefix_interval (opening_pos p u m)
    (fun _ h => opening_step p u h) hd
  refine ⟨a,b,i,j,fun r hr l hl => ?_⟩
  have v := neutral_field p u r
  have t := entry_binds p u (i.trans_lt hr.1) m l
  constructor
  · intro h
    by_contra! x
    exact (t.mp h.exists).not_ge (hr.2.le.trans ((w l hl).2 x))
  intro x
  obtain ⟨e,f⟩ := t.mpr (((w l hl).1 x).trans_lt hr.1)
  exact ⟨e,f,fun _ g => v.unique g f⟩

theorem neutral_prefix (p : 0 < z) (u : z < 1) (hr : 0 < r) (l : i < j)
    (b : j ≤ 2 * m) (h : Entry m j (neutral z r) e) :
    ∃! E, Entry m i (neutral z r) E ∧ E < e := by
  have t := single_total p.le r.toNNReal
  exact screened_prefix (single_off_center (Real.toNNReal_pos.mpr hr) z)
    (p.trans_eq t.symm) t.le u l b h

end Zitter.BoundElectron.Parity
