/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainGraph

/-!
# Placement of the external photon at maximal fermion-loop count

Before the charge-conjugation selection rule a triangle on a closed
line is possible. The rule eliminates precisely that alternative at
saturation. The remaining open line has its signal vertex between the
two internal photon ends.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace Diagram
variable {V I : Type} [Fintype V] (D : Diagram V I)
  {L : ℕ} (order : Fintype.card V = 2 * L + 1) (hl : 0 < L) (g : D.Proper)

private theorem contradiction_single (x : V) (e : ({x} : Set V) = univ)
    (h : 1 < Fintype.card V) : False := by
  have t : Subsingleton V := ⟨fun v w => by
    have p (u : V) : u = x := show u ∈ ({x} : Set V) by rw [e]; trivial
    exact (p v).trans (p w).symm⟩
  exact h.not_ge (Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _)

include order hl g in
theorem no_singleton (x : V) : D.follow x ≠ x := by
  intro fix
  have e (y : V) : D.follow y = x ↔ y = x :=
    ⟨fun k => D.follow.injective (k.trans fix.symm), fun k => k.symm ▸ fix⟩
  have a := g.light x {x} (singleton_nonempty _) (fun y _ => (e y).symm)
    (fun _ j k => iff_of_false j k)
  exact contradiction_single x a (by omega)

include order hl g in
theorem ends :
    D.source ≠ D.sink ∧ D.source ≠ D.signal ∧ D.sink ≠ D.signal := by
  have h (v : V) : v ∈ ({D.signal} : Set V) ↔ D.photon v ∈ ({D.signal} : Set V) := by
    simp only [Set.mem_singleton_iff]
    exact ⟨fun e => e.symm ▸ D.external_fixed,
      fun e => D.pair.injective (e.trans D.external_fixed.symm)⟩
  refine ⟨fun e => D.no_singleton order hl g _ (D.closing.trans e), ?_, ?_⟩
  · intro p
    have a := g.fermion D.source {D.signal} (singleton_nonempty _) (by
      intro v u w
      rw [← p, ← D.closing, Set.mem_singleton_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq, D.closing]
      exact iff_of_false w u) h
    exact contradiction_single _ a (by omega)
  intro p
  have a := g.fermion (D.follow.symm D.sink) {D.signal} (singleton_nonempty _) (by
    intro v u w
    rw [← p, Set.mem_singleton_iff, Set.mem_singleton_iff, ← Equiv.eq_symm_apply]
    exact iff_of_false u w) h
  exact contradiction_single _ a (by omega)

variable [DecidableEq V] [DecidableEq I]

/-- All vertices (including the possible external signal) on component i. -/
def vertices (i : I) := Finset.univ.filter fun v => D.wire v = i

theorem count_signal : (D.vertices (D.wire D.signal)).card =
    (D.ports (D.wire D.signal)).card + 1 := by
  have e : D.vertices (D.wire D.signal) =
      insert D.signal (D.ports (D.wire D.signal)) := by
    ext x
    by_cases h : x = D.signal <;> simp [h, vertices, mem_ports]
  rw [e, Finset.card_insert_of_notMem (by simp [mem_ports])]

theorem count_other {i : I} (h : i ≠ D.wire D.signal) : D.vertices i = D.ports i := by
  ext v
  by_cases hv : v = D.signal
  · simp [hv, vertices, mem_ports, Ne.symm h]
  simp [hv, vertices, mem_ports]

variable [Fintype I] (top : Fintype.card I = L)
include order hl g top

/-- The cancellation of odd closed loops is the charge-conjugation
selection rule. Here only exclusion of a three-vertex loop is needed. -/
theorem placement
    (noTriangle : ∀ i ≠ D.wire D.source, (D.vertices i).card ≠ 3) :
    D.wire D.signal = D.wire D.source ∧
    D.ports (D.wire D.source) = {D.source, D.sink} ∧
    D.follow D.source = D.signal ∧ D.follow D.signal = D.sink ∧
    ∀ i ≠ D.wire D.source, (D.vertices i).card = 2 := by
  have s : D.wire D.signal = D.wire D.source := by
    by_contra h
    apply noTriangle _ h
    rw [count_signal, D.saturated order hl g top]
  obtain ⟨e,a,b⟩ := D.ends order hl g
  have p : D.ports (D.wire D.source) = {D.source, D.sink} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · have j := (D.mem_ports (i := D.wire D.source)).mpr ⟨a,rfl⟩
      have k := D.mem_ports.mpr ⟨b,D.wire_ends.symm⟩
      exact Finset.insert_subset j (Finset.singleton_subset_iff.mpr k)
    rw [D.saturated order hl g top]
    simp [e]
  have u (x : V) (h : D.wire x = D.wire D.source) :
      x = D.signal ∨ x = D.source ∨ x = D.sink := by
    by_cases c : x = D.signal
    · exact Or.inl c
    have m := D.mem_ports.mpr ⟨c,h⟩
    rw [p, Finset.mem_insert, Finset.mem_singleton] at m
    exact Or.inr m
  have r : D.follow D.signal = D.sink := by
    rcases u _ ((D.stays D.signal).trans s) with h|h|h
    · exact (D.no_singleton order hl g _ h).elim
    · exact (b (D.follow.injective (D.closing.trans h.symm))).elim
    exact h
  refine ⟨s,p,?_,r,?_⟩
  · rcases u _ (D.stays D.source) with h|h|h
    · exact h
    · exact (D.no_singleton order hl g _ h).elim
    exact (a (D.follow.injective (h.trans r.symm))).elim
  intro i h
  rw [D.count_other (show i ≠ D.wire D.signal by rwa [s]), D.saturated order hl g top]

end Diagram

end Zitter.BubbleChain
