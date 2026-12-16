/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainGraph

/-!
# Concrete trivalent vertex diagrams

Give every component two internal photon ends. At the root place the
external photon between them. A permutation R routes each internal
photon to the next component. Single cycles and disconnected permutations
will give the positive and negative examples respectively.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace ChainExample
open Equiv.Perm
variable {I : Type} [DecidableEq I] (root : I)

abbrev Site (I : Type) := Option (I × Bool)

def owner : Site I → I
  | none => root
  | some (i,_) => i

def advance : Site I → Site I
  | none => some (root,true)
  | some (i,false) => if i = root then none else some (i,true)
  | some (i,true) => some (i,false)

private def previous : Site I → Site I
  | none => some (root,false)
  | some (i,true) => if i = root then none else some (i,false)
  | some (i,false) => some (i,true)

/-- Directed fermion step, including the artificial closure. -/
def path : Equiv.Perm (Site I) where
  toFun := advance root
  invFun := previous root
  left_inv := by
    rintro (_|⟨i,_|_⟩)
    · simp [advance, previous]
    · by_cases h : i = root <;> simp [advance, previous, h]
    simp [advance, previous]
  right_inv := by
    rintro (_|⟨i,_|_⟩)
    · simp [advance, previous]
    · simp [advance, previous]
    by_cases h : i = root <;> simp [advance, previous,h]

theorem path_apply (v : Site I) : path root v = advance root v := rfl

private theorem travel (x : Site I) :
    (path root).SameCycle x (some (owner root x,false)) := by
  rcases x with _|⟨i,_|_⟩
  · rw [owner, ← sameCycle_apply_left, ← sameCycle_apply_left]
    simp only [path_apply,advance]
    exact SameCycle.rfl
  · exact SameCycle.rfl
  rw [← sameCycle_apply_left]
  exact SameCycle.rfl

variable (R : Equiv.Perm I)

/-- Photon pairing from each exit to the next entry. -/
def link : Site I → Site I
  | none => none
  | some (i,true) => some (R i,false)
  | some (i,false) => some (R.symm i,true)

/-- One open fermion line, one external photon, and any number
of two-vertex closed lines. An arbitrary routing can leave the
graph disconnected. -/
def exampleGraph [Finite I] : Diagram (Site I) I where
  source := some (root,false)
  sink := some (root,true)
  signal := none
  follow := path root
  closing := rfl
  wire := owner root
  onto := fun i => ⟨some (i,false), rfl⟩
  stays := by
    rintro (_|⟨i,_|_⟩)
    · rfl
    · by_cases h : i = root <;> simp [path_apply, advance, owner, h]
    rfl
  along := by
    intro x y e
    have a := travel root x
    rw [e] at a
    obtain ⟨k,_,hk⟩ := (a.trans (travel root y).symm).exists_pow_eq'
    exact ⟨k,hk⟩
  photon := link R
  pair := by rintro (_|⟨i,_|_⟩) <;> simp [link]
  fixed := by rintro (_|⟨i,_|_⟩) <;> simp [link]

end ChainExample

end Zitter.BubbleChain
