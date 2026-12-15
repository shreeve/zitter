/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LocalFibre

/-!
# Every return of the fibre label propagates

A ratio with nonzero angular speed has a local inverse
on the visited branch. A time translate by a full number
of turns solves the same equation. If it meets the original
label once, it agrees for all time. The root count forces a
meeting among k+1 consecutive samples.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

open Polynomial
variable {k n : ℕ} {p p' : Polynomial ℂ} {x y : Spacetime} {z ε : ℂ}
variable {γ δ : ℝ → Spacetime} {m r s u t T : ℝ}

theorem projective_period (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (hm : m ≠ 0) (he : ε ≠ 0) (d : Differentiable ℝ γ)
    (nz : ∀ t, hopfForm k p (γ t) ≠ 0)
    (rel : ∀ t, hopfForm k p' (γ t) / hopfForm k p (γ t) =
      ε * helixPhase (-(2 * m)) t)
    (n : ℕ) (h : hopfLabel (γ (s + n * (π / m))) = hopfLabel (γ s)) :
    Function.Periodic (fun t => hopfLabel (γ t)) (n * (π / m)) := by
  let δ := fun t => γ (t + n * (π / m))
  have a : Differentiable ℝ δ := d.comp (differentiable_id.add_const _)
  have v t : hopfForm k p (δ t) ≠ 0 ∧ hopfForm k p' (δ t) / hopfForm k p (δ t) =
      ε * helixPhase (-(2 * m)) t :=
    ⟨nz _,(rel _).trans ((rotating_ratio_period hm ε).nat_mul n t)⟩
  exact projective_global_unique hp hq a d v (fun t => ⟨nz t,rel t⟩)
    (rotating_ratio_deriv hm he) h

private theorem equal_labels {α : Type*} {L : ℕ → α} {S : Finset α} (h : S.card ≤ k)
    (f : ∀ i, L i ∈ S) : ∃ i j, i < j ∧ j ≤ k ∧ L j = L i := by
  have w : S.card < (Finset.range (k+1)).card := by rw [Finset.card_range]; omega
  obtain ⟨i,a,j,b,n,e⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to w (f := L) fun i _ => f i
  rw [Finset.mem_range] at a b
  rcases lt_or_gt_of_ne n with u|u
  · exact ⟨i,j,u,by omega,e.symm⟩
  exact ⟨j,i,u,by omega,e⟩

theorem projective_period_bound (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (hm : m ≠ 0) (he : ε ≠ 0) (d : Differentiable ℝ γ)
    (nz : ∀ t, hopfForm k p (γ t) ≠ 0)
    (rel : ∀ t, hopfForm k p' (γ t) / hopfForm k p (γ t) =
      ε * helixPhase (-(2 * m)) t) :
    ∃ n : ℕ, 0 < n ∧ n ≤ k ∧
      Function.Periodic (fun t => hopfLabel (γ t)) (n * (π / m)) := by
  obtain ⟨S,c,f⟩ := rotating_ratio_labels hp hq hm he nz rel 0
  obtain ⟨i,j,h,y,e⟩ := equal_labels c f
  simp only [zero_add] at e
  refine ⟨j-i,by omega,by omega,projective_period hp hq hm he d nz rel
    (s := i * (π / m)) _ ?_⟩
  rw [Nat.cast_sub h.le,sub_mul,add_sub_cancel]
  exact e

theorem hopfPair_label_period (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (hm : m ≠ 0) (path : NullTrack (hopfPair k p p' m) γ) :
    (∃ n : ℕ, 0 < n ∧ n ≤ k ∧ Function.Periodic (fun t => hopfLabel (γ t)) (n * (π / m))) ∧
    ∀ s (n : ℕ), hopfLabel (γ (s + n * (π / m))) = hopfLabel (γ s) →
      Function.Periodic (fun t => hopfLabel (γ t)) (n * (π / m)) := by
  obtain ⟨nz,ε,a,rel⟩ := hopfPair_track_phase path
  have he : ε ≠ 0 := by rcases a with rfl|rfl <;> simp
  exact ⟨projective_period_bound hp hq hm he path.1 nz rel,
    fun _ n => projective_period hp hq hm he path.1 nz rel n⟩

end Zitter.SelfField
