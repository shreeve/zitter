/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOneCross

/-!
# Two sign reversals are necessary to preserve the doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- Three strictly alternating signs, counting neither a contact nor a
flat region as a sign reversal. -/
def Alternating (V W : ℝ → ℝ) : Prop :=
  ∃ x y z, 0 < x ∧ x < y ∧ y < z ∧
    ((V x < W x ∧ W y < V y ∧ V z < W z) ∨ (W x < V x ∧ V y < W y ∧ W z < V z))

theorem alternating_of_reversals (i : ¬ NoRise V W) (j : ¬ NoRise W V) :
    Alternating V W := by
  unfold NoRise at i j
  push Not at i j
  obtain ⟨x,y,hx,xy,u,v⟩ := i
  obtain ⟨a,b,ha,ab,p,t⟩ := j
  rcases lt_trichotomy x a with h|h|h
  · exact ⟨x,a,b,hx,h,ab.lt_of_ne (fun e => (e ▸ p : W b < V b).not_ge t.le),Or.inl ⟨u,p,t⟩⟩
  · subst x
    exact (u.not_ge p.le).elim
  exact ⟨a,x,y,ha,h,xy.lt_of_ne (fun e => (e ▸ u : V y < W y).not_ge v.le),Or.inr ⟨p,u,v⟩⟩

/-- No two-intersection assumption. The signs follow from *equal levels*.
V coincides with the point on some interval to the right of zero. -/
theorem ForceBand.must_alternate (v : ForceBand Z z V)
    (hk : 1 ≤ k) (hq : 0 < q) (hj : q ≤ Z)
    (i : IsLeast (channelLevels k V) (channelEnergy (singleShell q 0) k))
    (j : IsLeast (channelLevels (-(k + 1)) V) (root (q / (k + 1))))
    (w : ¬ EqOn V (point q) (Ioi 0))
    (h₀ : ∀ᶠ r in 𝓝[>] 0, V r = point q r) : Alternating V (point q) := by
  have t := v.one_cross hk hq hj i j w
  exact alternating_of_reversals (fun u => (lt_irrefl _ (t.1 u)))
    (fun u => (lt_irrefl _ (t.2 u h₀)))

end Zitter.BoundElectron
