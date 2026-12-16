/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainOrbit

/-!
# The maximal closed-loop sector has the chain topology

An explicit alternating traversal rules out multiple disconnected
cycles and determines a single ordering of all the two-vertex loops.
The hypothesis excluding a closed triangle is where charge conjugation
is used. This result concerns the trivalent vertex graphs before
counterterm bookkeeping.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace Diagram
open Equiv.Perm
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  (D : Diagram V I) {M : Equiv.Perm V} (g : D.Proper)
  (two : ∀ i, (D.ports i).card = 2) (p : D.Pairing M) (h : D.source ≠ D.signal)
include g two p h

/-- After following an internal photon from the source and switching
ends within its target component, the oriented orbit contains exactly
one representative of each fermion component. This includes the
one-edge self-loop and the two-edge cycle. -/
theorem visits_once (i : I) :
    ∃! x, (D.step M).SameCycle D.source x ∧ D.wire x = i := by
  let onPath := (D.step M).SameCycle D.source
  let seen (i : I) := ∃ x, onPath x ∧ D.wire x = i
  have base : onPath D.source := SameCycle.rfl
  have a (x : V) (hx : x ≠ D.signal) : seen (D.wire x) ↔ onPath x ∨ onPath (M x) := by
    constructor
    · rintro ⟨y,q,w⟩
      have hy := D.orbit_internal p h q
      rcases D.paired_or_same two p hx hy w.symm with rfl | rfl
      · exact Or.inl q
      exact Or.inr q
    rintro (j|j)
    · exact ⟨x,j,rfl⟩
    exact ⟨M x,j,p.own x⟩
  have b (x : V) : onPath (D.step M x) ↔ onPath x := sameCycle_apply_right
  have c (x : V) (hx : x ≠ D.signal) :
      seen (D.wire x) ↔ seen (D.wire (D.photon x)) := by
    have d := b (D.photon x)
    rw [step_apply, D.pair] at d
    rw [a x hx, a _ (D.paired_internal hx), ← d, ← step_apply, b, or_comm]
  have all := g.light D.signal {x | seen (D.wire x)} ⟨D.source,D.source,base,rfl⟩
    (fun x _ => by simp only [Set.mem_ofPred_eq, D.stays]) (fun x hx _ => c x hx)
  obtain ⟨v,hv⟩ := D.onto i
  have z : seen (D.wire v) := show v ∈ {x | seen (D.wire x)} by rw [all]; trivial
  rw [hv] at z
  obtain ⟨x,hx,k⟩ := z
  refine ⟨x,⟨hx,k⟩,?_⟩
  rintro y ⟨hy,l⟩
  have x0 := D.orbit_internal p h hx
  have y0 := D.orbit_internal p h hy
  rcases D.paired_or_same two p x0 y0 (k.trans l.symm) with r|r
  · exact r
  rw [r] at hy
  exact (D.separated_orbits p x0 ((SameCycle.symm hx).trans hy)).elim

omit g two p h in
/-- Classification of the trivalent proper-vertex sector with the largest
possible closed-loop count. Under charge conjugation the external signal
is on the open line, the closed components have exactly two vertices, and
the alternating photon traversal reaches every component exactly once. -/
theorem maximal_chain [Fintype I] {L : ℕ}
    (order : Fintype.card V = 2 * L + 1) (hl : 0 < L) (proper : D.Proper)
    (top : Fintype.card I = L)
    (noTriangle : ∀ i ≠ D.wire D.source, (D.vertices i).card ≠ 3) :
    D.follow D.source = D.signal ∧ D.follow D.signal = D.sink ∧
    D.ports (D.wire D.source) = {D.source,D.sink} ∧
    (∀ i ≠ D.wire D.source, (D.vertices i).card = 2) ∧
    ∃ M, D.Pairing M ∧ ∀ i, ∃! x, (D.step M).SameCycle D.source x ∧ D.wire x = i := by
  obtain ⟨_,k,l,r,w⟩ := D.placement order hl proper top noTriangle
  have d := D.saturated order hl proper top
  obtain ⟨M,t⟩ := D.pairing_exists d
  exact ⟨l,r,k,w,M,t,D.visits_once proper d t (D.ends order hl proper).2.1⟩

end Diagram

end Zitter.BubbleChain
