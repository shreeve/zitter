/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenCompare

/-!
# The lowest Cartesian levels of a screened point field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem ForceBand.minimum (v : ForceBand Z z V) (hk : k ≤ -1 ∨ 1 ≤ k) :
    ∃ E ∈ Ico (0 : ℝ) 1, IsLeast (channelLevels k V) E ∧
    ∃ P Q, Channel k 1 E V P Q ∧ Regular P Q ∧
      ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r) := by
  obtain ⟨E,i,P,Q,h,l,p⟩ := (v.phase hk).channel hk v.pos v.subcritical v.box v.cont
    ⟨z,v.tail,fun _ hr => (v.law _ (one_pos.trans_le hr)).1⟩
  refine ⟨E,i,⟨⟨by linarith only [i.1],P,Q,h,l⟩,?_⟩,P,Q,h,l,p⟩
  rintro e ⟨he,A,D,f,b⟩
  exact h.bounded_comparison (fun _ t => (p _ t).1)
    (fun _ hr => v.ratio_bound h l i.1 p hr) f b (fun r hr => ⟨le_rfl,(v.box r hr).2⟩) he

theorem ForceBand.cartesian (v : ForceBand Z z V) (l : ℕ) (flip : Bool)
    (i : IsLeast (channelLevels (-signedMass flip (l + 1)) V) E)
    (a : E ∈ Ico (0 : ℝ) 1) : IsLeast (angularLevels l flip V) E := by
  obtain ⟨b,P,Q,h,w⟩ := i.1
  have j := h.atomic w v.pos v.subcritical (abs_lt.mpr ⟨b,a.2⟩) v.box
  refine ⟨⟨b,P,Q,(partial_eigen _ _).mpr h,(partial_atomic _ _).mpr j⟩,?_⟩
  rintro e ⟨y,A,D,u,d⟩
  have f := (partial_eigen _ _).mp u
  exact i.2 ⟨y,A,D,f,f.from_atomic ((partial_atomic _ _).mp d)⟩

end Zitter.BoundElectron
