/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityPartner
import Zitter.BoundParityMultiplet

/-!
# Cartesian binding without any assumption of an infinite spectrum
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {l n : ℕ} {flip : Bool}

theorem Electric.state_iff (v : Electric z V Z) :
    StateAt l flip n V e ↔ ∃ F, Mode (-signedMass flip (l + 1)) n e V F := by
  constructor
  · rintro ⟨a,P,Q,h,b,i⟩
    have g := (partial_eigen _ _).mp h
    have t := g.from_atomic ((partial_atomic _ _).mp b)
    have u : e ∈ channelLevels (-signedMass flip (l + 1)) V := ⟨a.1,P,Q,g,t⟩
    obtain ⟨F,f⟩ := v.launch g.index ⟨(v.above_zero g.index u).le,a.2.le⟩
    obtain ⟨m,j⟩ := f.sector v u a.2
    have w : (m : ℕ∞) = n := (j.nodes v g t).symm.trans i
    rw [show n = m by exact_mod_cast w.symm]
    exact ⟨F,j⟩
  rintro ⟨F,f⟩
  have a := f.channel.atomic f.reg v.pos v.subcritical (abs_lt.mpr ⟨f.level.1,f.energy.2⟩) v.box
  exact ⟨⟨f.level.1,f.energy.2⟩,_,_,(partial_eigen _ _).mpr f.channel,(partial_atomic _ _).mpr a,
    f.nodes v f.channel f.reg⟩

theorem Electric.aligned (v : Electric z V Z) :
    StateAt l false n V e ↔ ∃ F, Mode (-(l + 1)) n e V F :=
  v.state_iff

theorem Electric.opposed (v : Electric z V Z) :
    StateAt l true n V e ↔ ∃ F, Mode (l + 1) n e V F := by
  simpa [signedMass] using (v.state_iff (l := l) (flip := true) (n := n) (e := e))

theorem Electric.unique (v : Electric z V Z)
    (f : StateAt l flip n V e) (g : StateAt l flip n V E) : e = E := by
  obtain ⟨_,a⟩ := v.state_iff.mp f
  obtain ⟨_,b⟩ := v.state_iff.mp g
  exact a.unique b

theorem Electric.predecessor (v : Electric z V Z)
    (m : AntitoneOn Z (Ioi 0)) (w : ∃ r s, 0 < r ∧ r ≤ s ∧ Z s < Z r)
    {i : ℕ} (y : i < 2 * n) (g : Entry n (i + 1) V e) :
    ∃ E < e, Entry n i V E := by
  obtain ⟨a,t⟩ : ∃ a : ℕ, i = 2 * a ∨ i = 2 * a + 1 := ⟨i / 2,by omega⟩
  rcases t with t|t
  · subst i
    obtain ⟨_,f⟩ := v.opposed.mp ((odd_entry _ _ _ _).mp g)
    obtain ⟨E,p,H,h⟩ := lower_parity v m w (next_index _) f
    refine ⟨E,p,(even_entry _ _ _ _).mpr ?_⟩
    rw [show n - a = n - (a + 1) + 1 by omega]
    exact v.aligned.mpr ⟨_,h⟩
  subst i
  rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega,even_entry] at g
  obtain ⟨_,f⟩ := v.aligned.mp g
  rw [Nat.cast_add,Nat.cast_one] at f
  obtain ⟨r,s,hr,i,q⟩ := w
  obtain ⟨E,p,H,h⟩ := lower_spin v ⟨r,hr,(v.field s (hr.trans_le i)).1.trans_lt q⟩
    (next_index a) f
  exact ⟨E,p,(odd_entry _ _ _ _).mpr (v.opposed.mpr ⟨_,h⟩)⟩

end Zitter.BoundElectron.Parity
