/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# How many independent closed fermion lines can a vertex have?

The combinatorial input is a trivalent QED three-point graph with two
external fermion ends and one external photon. All other photon ends
are paired. One-particle irreducibility means connectivity after any
one internal line is removed. No drawing or planarity is assumed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


/-- A trivalent vertex graph before mass or counterterm assignments.
V indexes interaction vertices, I indexes fermion components including
the open one. To store the directed fermion lines as a permutation,
close the open path by one artificial step from sink to source. This
step is *always* ignored in the test for one-particle irreducibility. -/
structure Diagram (V I : Type) where
  source : V
  sink : V
  signal : V
  follow : Equiv.Perm V
  closing : follow sink = source
  wire : V → I
  onto : Surjective wire
  stays : ∀ x, wire (follow x) = wire x
  along : ∀ {x y}, wire x = wire y → ∃ k : ℕ, (follow ^ k) x = y
  photon : V → V
  pair : Involutive photon
  fixed : ∀ x, photon x = x ↔ x = signal

namespace Diagram
variable {V I : Type} (D : Diagram V I)

/-- Test every cut by removing a fermion propagator or a photon
propagator. Omitting the dummy step or the unpaired photon end also
tests ordinary connectedness. -/
structure Proper : Prop where
  fermion (d : V) (s : Set V) (h : s.Nonempty)
    (a : ∀ x, x ≠ D.sink → x ≠ d → (x ∈ s ↔ D.follow x ∈ s))
    (b : ∀ x, x ∈ s ↔ D.photon x ∈ s) : s = univ
  light (d : V) (s : Set V) (h : s.Nonempty)
    (a : ∀ x, x ≠ D.sink → (x ∈ s ↔ D.follow x ∈ s))
    (b : ∀ x, x ≠ d → D.photon x ≠ d → (x ∈ s ↔ D.photon x ∈ s)) : s = univ

theorem wire_ends : D.wire D.source = D.wire D.sink :=
  D.closing ▸ D.stays D.sink

theorem external_fixed : D.photon D.signal = D.signal := (D.fixed _).mpr rfl

theorem paired_internal {x : V} (h : x ≠ D.signal) : D.photon x ≠ D.signal :=
  fun e => h (D.pair.injective (e.trans D.external_fixed.symm))

variable [Fintype V] [DecidableEq V] [DecidableEq I]

/-- Internal photon ends on a given fermion line. The vertex of the
external photon is removed before counting. -/
def ports (i : I) := (Finset.univ.erase D.signal).filter fun v => D.wire v = i

theorem mem_ports {v : V} {i : I} :
    v ∈ D.ports i ↔ v ≠ D.signal ∧ D.wire v = i := by
  simp [ports]

/-- A loop with zero or one internal photon end would be isolated by
deleting at most one photon. This argument applies to the open line too. -/
theorem degree {L : ℕ} (order : Fintype.card V = 2 * L + 1) (hl : 0 < L)
    (g : D.Proper) (i : I) : 2 ≤ (D.ports i).card := by
  by_contra! h
  have : Nonempty V := ⟨D.signal⟩
  obtain ⟨d,hd⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (show (D.ports i).card ≤ 1 by omega)
  have e (x : V) (hx : x ≠ d) (p : D.wire x = i) : D.photon x = x := by
    apply (D.fixed x).mpr
    by_contra j
    exact hx (Finset.mem_singleton.mp (hd (D.mem_ports.mpr ⟨j,p⟩)))
  obtain ⟨v,hv⟩ := D.onto i
  have z := g.light d {x | D.wire x = i} ⟨v,hv⟩ (by simp [D.stays]) (by
    intro x hx q
    change D.wire x = i ↔ D.wire (D.photon x) = i
    constructor
    · intro r
      rwa [e x hx r]
    intro r
    have m := e _ q r
    rw [D.pair] at m
    exact (congrArg D.wire m).trans r)
  have all : D.ports i = Finset.univ.erase D.signal := by
    ext x
    have m : D.wire x = i := show x ∈ {y | D.wire y = i} by rw [z]; trivial
    simp [mem_ports, m]
  rw [all, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  omega

variable [Fintype I]

theorem port_count {L : ℕ} (order : Fintype.card V = 2 * L + 1) :
    ∑ i, (D.ports i).card = 2 * L := by
  unfold ports
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Finset.card_erase_of_mem, order]

omit [DecidableEq V] [DecidableEq I] in
/-- With 2L+1 interaction vertices there are at most L-1 closed
fermion loops, even without using charge conjugation. -/
theorem component_bound {L : ℕ} (order : Fintype.card V = 2 * L + 1) (hl : 0 < L)
    (g : D.Proper) : Fintype.card I ≤ L := by
  classical
  have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => D.degree order hl g i)
  rw [D.port_count order, Finset.sum_const, Finset.card_univ, smul_eq_mul] at m
  omega

/-- At maximal loop count every line has exactly two internal photon ends. -/
theorem saturated {L : ℕ} (order : Fintype.card V = 2 * L + 1) (hl : 0 < L)
    (g : D.Proper) (top : Fintype.card I = L) (i : I) : (D.ports i).card = 2 := by
  have h := D.degree order hl g
  refine (h i).eq_or_lt.elim Eq.symm (fun q => ?_)
  have m := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i)
    ⟨i, Finset.mem_univ i, q⟩
  rw [D.port_count order, Finset.sum_const, Finset.card_univ, smul_eq_mul, top] at m
  omega

end Diagram

end Zitter.BubbleChain
