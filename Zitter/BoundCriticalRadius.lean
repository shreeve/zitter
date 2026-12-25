/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalRim

/-!
# There is exactly one critical radius for every orbital and radial label
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

def critical (z k : ℝ) (n : ℕ) :=
  sInf {r | 0 < r ∧ rim z k r = target k n r}

theorem critical_unique (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hr : 0 < r) (hs : 0 < s) (a : rim z k r = target k n r) (b : rim z k s = target k n s) :
    r = s := by
  rcases lt_trichotomy r s with i|i|i
  · exact (b.le.not_gt (rim_rises p u hk hr i a.ge)).elim
  · exact i
  · exact (a.le.not_gt (rim_rises p u hk hs i b.ge)).elim

theorem critical_spec (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    0 < critical z k n ∧ rim z k (critical z k n) = target k n (critical z k n) := by
  obtain ⟨r,hr,i⟩ := small_rim p u hk n
  obtain ⟨s,hs,j⟩ := ((eventually_gt_atTop (0 : ℝ)).and (large_rim p u hk n)).exists
  obtain ⟨x,hx,d⟩ := isPreconnected_Ioi.intermediate_value₂ hr hs
    (rim_continuous p u hk) (target_continuous k n) i.le j.le
  have h : IsLeast {a | 0 < a ∧ rim z k a = target k n a} x :=
    ⟨⟨hx,d⟩,fun _ h => (critical_unique p u hk hx h.1 d h.2).le⟩
  rw [critical,h.csInf_eq]
  exact h.1

theorem critical_lt (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hr : 0 < r) (n : ℕ) :
    critical z k n < r ↔ target k n r < rim z k r := by
  obtain ⟨hs,b⟩ := critical_spec p u hk n
  refine ⟨fun i => rim_rises p u hk hs i b.ge,fun i => ?_⟩
  rcases lt_trichotomy (critical z k n) r with l|l|l
  · exact l
  · rw [← l,b] at i
    exact (lt_irrefl _ i).elim
  · exact (b.le.not_gt (rim_rises p u hk hr l i.le)).elim

theorem neutral_binds (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hr : 0 < r) (n : ℕ) :
    (∃ e F, Mode k n e (neutral z r) F) ↔ critical z k n < r :=
  (rim_test p u hk hr n).trans (critical_lt p u hk hr n).symm

end Zitter.BoundElectron.Parity
