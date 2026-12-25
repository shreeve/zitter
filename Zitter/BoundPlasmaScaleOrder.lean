/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleCrossing

/-!
# A projective comparison through arbitrarily many nodes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}

variable {S : ℝ → ℝ}


theorem Dilation.protect (h : Dilation S k u v a b F G) (hr : 0 < r) (i : r ≤ s)
    (p : 0 < skew k u v a b F G r) (l : -(π / 2) ≤ scaleGap a b F G s)
    (j : ∀ x ∈ Icc r s, scaleGap a b F G x ≤ π / 2) : 0 < skew k u v a b F G s := by
  by_cases m : ∀ x ∈ Icc r s, -(π / 2) ≤ scaleGap a b F G x
  · exact h.transport hr i (fun x hx => ⟨m x hx,j x hx⟩) p
  push Not at m
  obtain ⟨x,hx,y⟩ := m
  have hx₀ := hr.trans_le hx.1
  have c : ContinuousOn (fun t => scaleGap a b F G t + π / 2) (Icc x s) :=
    fun _ ht => ((h.gap_step (hx₀.trans_le ht.1)).add_const _).continuousAt.continuousWithinAt
  obtain ⟨t,ht,w,z⟩ := last_passage hx.2 c (by linarith only [y]) (by linarith only [l])
  refine h.transport (hx₀.trans_le ht.1) ht.2 (fun q hq =>
    ⟨?_,j _ ⟨hx.1.trans (ht.1.trans hq.1),hq.2⟩⟩) ((h.boundary _).1 ?_)
  · linarith only [z _ hq]
  linarith only [w]

theorem Dilation.order (h : Dilation S k u v a b F G) (hx : 0 < x) :
    scaleGap a b F G x < π / 2 ∧
    (-(π / 2) ≤ scaleGap a b F G x → 0 < skew k u v a b F G x) := by
  obtain ⟨r,⟨q,w⟩,hr,i⟩ := (h.starts.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hx))).exists
  have t (s : ℝ) (hs : r ≤ s) : scaleGap a b F G s < π / 2 := by
    by_contra! l
    obtain ⟨y,hy,p,_,j⟩ := first_contact hr hs (fun _ hz => h.gap_step hz) q l
    exact ((h.boundary y).2 p).not_ge
      (h.protect hr hy.1.le w (by rw [p]; linarith only [pi_pos]) j).le
  exact ⟨t _ i,fun l => h.protect hr i w l (fun _ hy => (t _ hy.1).le)⟩

end Zitter.BoundElectron.Parity
