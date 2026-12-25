/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityBinding

/-!
# Bound members of a partially or completely screened shell form an initial segment
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n i j : ℕ}

/-- The conclusion constructs each predecessor. It makes no
existence assumption for any level other than entry j. -/
theorem Electric.prefix (v : Electric z V Z) (m : AntitoneOn Z (Ioi 0))
    (w : ∃ r s, 0 < r ∧ r ≤ s ∧ Z s < Z r)
    (l : i < j) (u : j ≤ 2 * n) (h : Entry n j V e) :
    ∃! E, Entry n i V E ∧ E < e := by
  have y : ∃ E < e, Entry n i V E := by
    have r : i + 1 ≤ j := l
    clear l
    induction j, r using Nat.le_induction generalizing e with
    | base => exact v.predecessor m w (by omega) h
    | succ j ij ih =>
      obtain ⟨x,hx,a⟩ := v.predecessor m w (by omega) h
      obtain ⟨b,t,f⟩ := ih (by omega) a
      exact ⟨b,t.trans hx,f⟩
  obtain ⟨E,p,f⟩ := y
  exact ⟨E,⟨f,p⟩,fun _ t => v.unique t.1 f⟩

/-- At every principal label, including for exactly neutral sources,
no higher entry survives alone. Each earlier member exists uniquely
and has strictly smaller energy. The cloud is an arbitrary finite
nonnegative radial measure with no atom at zero, subtracted from
the field of the point charge. -/
theorem screened_prefix (a : μ {0} = 0) (p : 0 < μ.real univ) (q : μ.real univ ≤ z)
    (t : z < 1) (l : i < j) (u : j ≤ 2 * n) (h : Entry n j (shield z μ) e) :
    ∃! E, Entry n i (shield z μ) E ∧ E < e :=
  (cloud_electric (p.trans_le q) q t).prefix (cloud_decreases μ z)
    (cloud_change a p z) l u h

/-- The second shell as an immediate example. Observation of a bound
2P_(3/2) alone forces both lower states, in strict order. -/
theorem screened_second (a : μ {0} = 0) (p : 0 < μ.real univ) (q : μ.real univ ≤ z)
    (t : z < 1) (h : StateAt 1 false 0 (shield z μ) e) :
    ∃ x y, StateAt 0 false 1 (shield z μ) x ∧ StateAt 0 true 0 (shield z μ) y ∧ x < y ∧ y < e := by
  have w : Entry 1 2 (shield z μ) e := h
  obtain ⟨y,⟨i,u⟩,_⟩ := screened_prefix a p q t (show 1 < 2 by decide) (by decide) w
  obtain ⟨x,⟨j,l⟩,_⟩ := screened_prefix a p q t (show 0 < 1 by decide) (by decide) i
  exact ⟨x,y,j,i,l,u⟩

end Zitter.BoundElectron.Parity
