/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPlacement

/-!
# Two pairings give an oriented traversal

Alternate the photon pairing with passage to the other internal end on
the same fermion component. A trajectory cannot return to the opposite
end of a component already visited. A supposed return after k+2 steps
would give a return after k steps starting one edge later.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace Diagram
open Equiv.Perm
variable {V I : Type} (D : Diagram V I)

/-- Exchange the two ends of each photon, and fix the external signal. -/
def across : Equiv.Perm V := ⟨D.photon,D.photon,D.pair,D.pair⟩

/-- Any pairing of the two internal photon ends on each fermion component.
Exactly the signal vertex is left fixed. -/
structure Pairing (M : Equiv.Perm V) : Prop where
  own (x : V) : D.wire (M x) = D.wire x
  back (x : V) : M (M x) = x
  fixed (x : V) : M x = x ↔ x = D.signal

variable {M : Equiv.Perm V} {x : V}

theorem Pairing.preserve {D : Diagram V I} (p : D.Pairing M)
    (hx : x ≠ D.signal) : M x ≠ D.signal :=
  fun e => hx (M.injective (e.trans ((p.fixed _).mpr rfl).symm))

/-- Following a photon and passing to the other end is one oriented step. -/
def step (M : Equiv.Perm V) := M * D.across

theorem step_apply (M : Equiv.Perm V) (x : V) : D.step M x = M (D.photon x) := rfl

theorem no_reverse (p : D.Pairing M) (hx : x ≠ D.signal) (k : ℕ) :
    (D.step M ^ k) x ≠ M x := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    match k with
    | 0 =>
      rw [pow_zero, Equiv.Perm.one_apply]
      exact Ne.symm (mt (p.fixed x).mp hx)
    | 1 =>
      rw [pow_one, step_apply]
      exact fun e => hx ((D.fixed _).mp (M.injective e))
    | k+2 =>
      intro a
      have j := p.preserve (D.paired_internal hx)
      apply ih k (by omega) (x := D.step M x) j
      apply (D.step M).injective
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_assoc,
        ← pow_succ, ← pow_succ', a]
      rw [D.step_apply M x, p.back, step_apply, D.pair]

theorem separated_orbits [Finite V] (p : D.Pairing M) (hx : x ≠ D.signal) :
    ¬ (D.step M).SameCycle x (M x) := by
  intro e
  obtain ⟨k,_,j⟩ := e.exists_pow_eq'
  exact D.no_reverse p hx k j

theorem orbit_internal (p : D.Pairing M) (h : D.source ≠ D.signal)
    (e : (D.step M).SameCycle D.source x) : x ≠ D.signal := by
  have z : D.step M D.signal = D.signal := by
    rw [step_apply, D.external_fixed]
    exact (p.fixed _).mpr rfl
  intro a
  rw [a] at e
  exact h (e.eq_of_right z)

private theorem other_unique {s : Finset V} {u v w : V} (hs : s.card = 2)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (a : v ≠ u) (b : w ≠ u) : v = w := by
  classical
  have e := Finset.card_erase_of_mem hu
  rw [hs] at e
  exact Finset.card_le_one.mp e.le v (Finset.mem_erase.mpr ⟨a,hv⟩) w
    (Finset.mem_erase.mpr ⟨b,hw⟩)

variable [Fintype V] [DecidableEq V] [DecidableEq I] (two : ∀ i, (D.ports i).card = 2)
include two

/-- At degree two the opposite end exists and is unique. -/
theorem pairing_exists : ∃ M, D.Pairing M := by
  have c (x : V) : ∃ y, D.wire y = D.wire x ∧
      (x = D.signal → y = x) ∧ (x ≠ D.signal → y ≠ D.signal ∧ y ≠ x) := by
    by_cases h : x = D.signal
    · exact ⟨x,rfl,fun _ => rfl,fun u => (u h).elim⟩
    have e := Finset.card_erase_of_mem (D.mem_ports.mpr ⟨h,rfl⟩)
    rw [two] at e
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((D.ports (D.wire x)).erase x).card by omega)
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hy
    have j := D.mem_ports.mp b
    exact ⟨y,j.2,fun u => (h u).elim,fun _ => ⟨j.1,a⟩⟩
  choose m o e a using c
  have w : Involutive m := by
    intro x
    by_cases h : x = D.signal
    · rw [e x h, e x h]
    have p := a x h
    have q := a (m x) p.1
    exact other_unique (two (D.wire x)) (D.mem_ports.mpr ⟨p.1,o x⟩)
      (D.mem_ports.mpr ⟨q.1,(o _).trans (o _)⟩) (D.mem_ports.mpr ⟨h,rfl⟩) q.2 p.2.symm
  exact ⟨⟨m,m,w,w⟩,o,w,fun x =>
    ⟨fun z => Classical.byContradiction fun h => (a x h).2 z, e x⟩⟩

theorem paired_or_same (p : D.Pairing M) {y : V} (hx : x ≠ D.signal) (hy : y ≠ D.signal)
    (e : D.wire x = D.wire y) : y = x ∨ y = M x := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  exact other_unique (two (D.wire x)) (D.mem_ports.mpr ⟨hx,rfl⟩) (D.mem_ports.mpr ⟨hy,e.symm⟩)
    (D.mem_ports.mpr ⟨p.preserve hx,p.own x⟩) h (mt (p.fixed x).mp hx)

end Diagram

end Zitter.BubbleChain
