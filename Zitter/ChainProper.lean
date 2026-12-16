/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainExample
import Zitter.ChainTopology

/-!
# Sharpness and a disconnected non-example

If R is cyclic the constructed graph stays connected on removing
any one line. With the identity routing the same local valences
give a disconnected graph when at least two components are present.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace ChainExample
variable {I : Type} [Finite I] [DecidableEq I]
  (root : I) (R : Equiv.Perm I)

omit [DecidableEq I] in
/-- Propagate a yes-or-no test around the cycle. At most one missing
comparison cannot break the conclusion, by bijectivity. -/
private theorem circuit (cyc : ∀ i, ∃ n : ℕ, (R ^ n) root = i)
    (P : I → Prop) (a : I) (h : ∀ i ≠ a, P i ↔ P (R i)) :
    ∀ i, P i ↔ P root := by
  classical
  let _ := Fintype.ofFinite I
  let w (i : I) := if P i then (1:ℕ) else 0
  have q : w a = w (R a) := by
    have e := (Equiv.sum_comp R w).symm
    have j : (∑ i ∈ Finset.univ.erase a, w i) = ∑ i ∈ Finset.univ.erase a, w (R i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [w,h i (Finset.mem_erase.mp hi).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
        ← Finset.sum_erase_add _ (fun i => w (R i)) (Finset.mem_univ a), j] at e
    exact Nat.add_left_cancel e
  have step (i : I) : P i ↔ P (R i) := by
    by_cases b : i = a
    · subst i
      by_cases p : P a <;> by_cases u : P (R a) <;> simp [w,p,u] at q ⊢
    exact h i b
  intro i
  obtain ⟨n,rfl⟩ := cyc i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (step _).symm.trans ih

omit [Finite I] [DecidableEq I] in
private theorem cover (s : Set (Site I)) (hs : s.Nonempty)
    (left : ∀ i, some (i, false) ∈ s ↔ some (root, false) ∈ s)
    (right : ∀ i, some (i, true) ∈ s ↔ some (root, false) ∈ s)
    (middle : none ∈ s ↔ some (root, false) ∈ s) : s = univ := by
  have h (v : Site I) : v ∈ s ↔ some (root, false) ∈ s := by
    rcases v with _|⟨i,_|_⟩
    · exact middle
    · exact left i
    exact right i
  obtain ⟨v,hv⟩ := hs
  exact eq_univ_of_forall fun x => (h x).mpr ((h v).mp hv)

private theorem drop_fermion (cyc : ∀ i, ∃ n : ℕ, (R ^ n) root = i)
    (d : Site I) (s : Set (Site I)) (hs : s.Nonempty)
    (a : ∀ x, x ≠ some (root, true) → x ≠ d → (x ∈ s ↔ advance root x ∈ s))
    (b : ∀ x, x ∈ s ↔ link R x ∈ s) : s = univ := by
  have light (i : I) : some (i, true) ∈ s ↔ some (R i, false) ∈ s := b _
  have left : ∀ i, some (i, false) ∈ s ↔ some (root, false) ∈ s := by
    apply circuit root R cyc (fun i => some (i, false) ∈ s) (owner root d)
    intro i h
    refine Iff.trans ?_ (light i)
    have e := a (some (i, false)) (by simp) (fun w => h (congrArg (owner root) w))
    by_cases x : i = root
    · subst i
      have v := a none (by simp) (fun z => h (congrArg (owner root) z))
      simpa only [advance, ite_true] using (show _ from
        (show some (root, false) ∈ s ↔ none ∈ s by simpa [advance] using e).trans v)
    simpa [advance,x] using e
  have right (i : I) := (light i).trans (left _)
  refine cover root s hs left right ?_
  by_cases t : none = d
  · have u := a (some (root, false)) (by simp) (by simp [← t])
    simpa [advance] using u.symm
  exact (a none (by simp) t).trans (right root)

private def bad (d : Site I) : I :=
  match d with
  | none => root
  | some (i, true) => i
  | some (i, false) => R.symm i

private theorem drop_photon (cyc : ∀ i, ∃ n : ℕ, (R ^ n) root = i)
    (d : Site I) (s : Set (Site I)) (hs : s.Nonempty)
    (a : ∀ x, x ≠ some (root, true) → (x ∈ s ↔ advance root x ∈ s))
    (b : ∀ x, x ≠ d → link R x ≠ d → (x ∈ s ↔ link R x ∈ s)) : s = univ := by
  have middle : none ∈ s ↔ some (root, false) ∈ s := by
    simpa [advance] using (a (some (root, false)) (by simp)).symm
  have turn (i : I) : some (i, false) ∈ s ↔ some (i, true) ∈ s := by
    by_cases e : i = root
    · subst i
      exact middle.symm.trans (a none (by simp))
    simpa [advance,e] using a (some (i, false)) (by simp)
  have left : ∀ i, some (i, false) ∈ s ↔ some (root, false) ∈ s := by
    apply circuit root R cyc (fun i => some (i, false) ∈ s) (bad root R d)
    intro i h
    refine (turn i).trans (b (some (i, true)) ?_ ?_)
    · intro e
      rw [← e] at h
      exact h rfl
    intro e
    rw [← e] at h
    exact h (by simp [bad,link])
  exact cover root s hs left (fun i => (turn i).symm.trans (left i)) middle

theorem example_proper (cyc : ∀ i, ∃ n : ℕ, (R ^ n) root = i) :
    (exampleGraph root R).Proper :=
  ⟨drop_fermion root R cyc,drop_photon root R cyc⟩

/-- For every n a proper trivalent graph has exactly n closed
fermion loops at order n+1. This realizes the bound. -/
theorem sharp (n : ℕ) :
    let D := exampleGraph (0 : Fin (n+1)) (finRotate (n+1))
    Fintype.card (Site (Fin (n+1))) = 2 * (n+1) + 1 ∧
      D.Proper ∧ (∀ i ≠ D.wire D.source, (D.vertices i).card = 2) ∧
      (∃ M, D.Pairing M) ∧ ¬ D.Pairing 1 := by
  let D := exampleGraph (0 : Fin (n+1)) (finRotate (n+1))
  have a : Fintype.card (Site (Fin (n+1))) = 2*(n+1)+1 := by
    simp [Site, mul_comm]
  have h : D.Proper := by
    refine example_proper _ _ (fun i => ⟨i.val, ?_⟩)
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have t := D.saturated a (Nat.succ_pos n) h (Fintype.card_fin _)
  refine ⟨a,h,?_,D.pairing_exists t,fun p => ?_⟩
  · intro i hi
    rw [D.count_other (show i ≠ D.wire D.signal from hi),t]
  exact (D.ends a (Nat.succ_pos n) h).2.1 ((p.fixed D.source).mp rfl)

/-- Identical local counts with the two components disconnected fail
the one-particle-irreducibility test. -/
theorem disconnected :
    ¬ (exampleGraph (0 : Fin 2) (1 : Equiv.Perm (Fin 2))).Proper := by
  intro g
  let s : Set (Site (Fin 2)) := {x | owner 0 x = 0}
  have p := g.light none s ⟨none,rfl⟩
    (fun x _ => by
      change owner 0 x = 0 ↔ owner 0 (advance 0 x) = 0
      rcases x with _|⟨i,_|_⟩
      · exact Iff.rfl
      · by_cases e : i = 0 <;> simp [advance,owner,e]
      exact Iff.rfl)
    (fun x _ _ => by
      change owner 0 x = 0 ↔ owner 0 (link 1 x) = 0
      rcases x with _|⟨i,_|_⟩ <;> exact Iff.rfl)
  have w : some (1, false) ∈ s := by rw [p]; trivial
  exact one_ne_zero (show (1:Fin 2) = 0 from w)

end ChainExample

end Zitter.BubbleChain
