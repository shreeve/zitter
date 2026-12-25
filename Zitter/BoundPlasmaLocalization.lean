/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaNodes

/-!
# When a state exactly at rest energy is normalizable
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem EdgeShot.atomic (f : EdgeShot k n V F) (v : Electric z V Z) (i : 2 * power k < -1)
    (l : ℕ) (flip : Bool) : AtomicWave (partialWave l flip (large k F) (small k F)) := by
  have b := f.regular (f.decay (by linarith only [i]))
  have t := f.finite i
  have u := f.channel.coulomb b v.pos v.subcritical v.box t
  have p (r : ℝ) : 0 < density (large k F) (small k F) r := by
    rw [polar_density]
    exact exp_pos _
  refine (partial_atomic _ _).mpr ⟨?_,?_⟩
  · apply (integral_pos_iff_support_of_nonneg (fun x => (p x).le) t).mpr
    have h : Function.support (density (large k F) (small k F)) = univ :=
      eq_univ_of_forall (fun x => (p x).ne')
    rw [h,Measure.restrict_apply_univ]
    exact Measure.measure_pos_of_mem_nhds volume (x := 1) (Ioi_mem_nhds one_pos)
  apply (integral_pos_iff_support_of_nonneg_ae _ u).mpr
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    have a : Ioi 0 ⊆ Function.support (fun r => density (large k F) (small k F) r / r) ∩
        Ioi (0 : ℝ) := fun x hx => ⟨(div_pos (p x) hx).ne',hx⟩
    exact (Measure.measure_pos_of_mem_nhds volume (x := 1) (Ioi_mem_nhds one_pos)).trans_le
      (measure_mono a)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (div_pos (p x) hx).le

/-- This is a threshold state, not an energy in the open gap. -/
def EdgeState (l : ℕ) (flip : Bool) (n : ℕ) (V : ℝ → ℝ) : Prop :=
  ∃ P Q, Eigen 1 1 V (partialWave l flip P Q) ∧ AtomicWave (partialWave l flip P Q) ∧
    {r | 0 < r ∧ P r = 0}.encard = n

theorem edge_localized {l : ℕ} {flip : Bool} (v : Electric z V Z)
    (f : EdgeShot (-signedMass flip (l + 1)) n V F) :
    EdgeState l flip n V ↔ 0 < l ∨ flip = true := by
  have w : power (-signedMass flip (l + 1)) =
      -(l : ℝ) - (if flip then 1 else 0) := by
    cases flip
    · rw [signedMass,ite_eq_right (by decide),minus_power (next_index l)]
      simp
    simp only [signedMass,ite_true,neg_neg,plus_power (next_index l)]
    ring
  constructor
  · rintro ⟨P,Q,h,b,_⟩
    by_contra! a
    have i : l = 0 := by omega
    have j : flip = false := by simpa using a.2
    exact f.no_atomic (by rw [w,i,j]; norm_num) ((partial_eigen _ _).mp h) b
  intro t
  have i : 2 * power (-signedMass flip (l + 1)) < -1 := by
    rw [w]
    rcases t with h|rfl
    · have p : (1 : ℝ) ≤ l := by exact_mod_cast h
      split <;> linarith only [p]
    simp only [ite_true]
    linarith only [Nat.cast_nonneg (α := ℝ) l]
  exact ⟨_,_,(partial_eigen _ _).mpr f.channel,f.atomic v i _ _,f.nodes v⟩

end Zitter.BoundElectron.Parity
