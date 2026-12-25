/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaLocalization
import Zitter.BoundCriticalPrefix

/-!
# Bound and threshold states of a screened atom
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem Cloud.every_prefix (v : Cloud z B C) (m : ℕ) (hd : n ≤ 2 * m + 1) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ ∀ r ∈ Ioo a b, ∀ i ≤ 2 * m,
      (∃! e, Entry m i (B r) e) ↔ i < n := by
  obtain ⟨a,b,i,j,w⟩ := prefix_interval (v.threshold_pos m)
    (fun _ h => v.threshold_step h) hd
  refine ⟨a,b,i,j,fun r hr l hl => ?_⟩
  have t := v.entry_binds (i.trans_lt hr.1) m l
  constructor
  · intro h
    by_contra! x
    exact (t.mp h.exists).not_ge (hr.2.le.trans ((w l hl).2 x))
  intro x
  obtain ⟨e,f⟩ := t.mpr (((w l hl).1 x).trans_lt hr.1)
  exact ⟨e,f,fun _ g => (v.electric (i.trans_lt hr.1)).unique g f⟩

theorem Cloud.edge_state (v : Cloud z B C) (l n : ℕ) (flip : Bool) :
    EdgeState l flip n (B (lengthAt B (-signedMass flip (l + 1)) n)) ↔
      0 < l ∨ flip = true := by
  have hk : -signedMass flip ((l : ℝ) + 1) ≤ -1 ∨ 1 ≤ -signedMass flip ((l : ℝ) + 1) := by
    cases flip <;> simp [signedMass]
  exact edge_localized (v.electric (v.positive hk n)) (v.edge hk n)

variable {δ : ℝ}

/-- In atomic units delta is Z times the Debye length in Bohr radii.
With the reduced Compton length as unit it is z times the length. -/
def scaledLength (z k : ℝ) (n : ℕ) := z * lengthAt (debye z) k n

def screenedAtom (z δ : ℝ) := debye z (δ / z)

theorem debye_state (p : 0 < z) (u : z < 1) (a : 0 < δ) (l n : ℕ) (flip : Bool) :
    (∃ e, StateAt l flip n (screenedAtom z δ) e) ↔
      scaledLength z (-signedMass flip (l + 1)) n < δ := by
  have d := div_pos a p
  have v := debye_cloud p u
  have hk : -signedMass flip ((l : ℝ) + 1) ≤ -1 ∨ 1 ≤ -signedMass flip ((l : ℝ) + 1) := by
    cases flip <;> simp [signedMass]
  rw [scaledLength,← lt_div_iff₀' p,← v.binds hk d]
  simp_rw [screenedAtom,(v.electric d).state_iff]
  rfl

/-- At the critical length itself, the rest-energy solution is
normalizable exactly for nonzero orbital angular momentum. -/
theorem debye_edge_state (p : 0 < z) (u : z < 1) (l n : ℕ) (flip : Bool) :
    EdgeState l flip n (screenedAtom z (scaledLength z (-signedMass flip (l + 1)) n)) ↔
      0 < l ∨ flip = true := by
  rw [screenedAtom,scaledLength,mul_div_cancel_left₀ _ p.ne']
  exact (debye_cloud p u).edge_state l n flip

end Zitter.BoundElectron.Parity
