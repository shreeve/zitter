/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiPath

/-!
# Calibrating every Fermi shape to the same 1s energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem continuous_positive_level {w : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {D : Set ℝ}
    (h : ∀ x ∈ D, 0 < w x ∧ F x (w x) = E)
    (c : ∀ y, 0 < y → ContinuousOn (fun x => F x y) D)
    (s : ∀ x ∈ D, StrictMonoOn (F x) (Ioi 0)) :
    ContinuousOn w D := by
  intro x hx
  obtain ⟨a, b⟩ := h x hx
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    rcases le_or_gt y 0 with i|i
    · filter_upwards [self_mem_nhdsWithin] with u hu using i.trans_lt (h _ hu).1
    have t := (s _ hx i a hy).trans_eq b
    filter_upwards [self_mem_nhdsWithin,
      (c _ i _ hx).tendsto.eventually (gt_mem_nhds t)] with u hu j
    exact ((s _ hu).lt_iff_lt i (h _ hu).1).mp ((mem_Iio.mp j).trans_eq (h u hu).2.symm)
  intro y hy
  have v := a.trans hy
  have t := b.symm.trans_lt (s _ hx a v hy)
  filter_upwards [self_mem_nhdsWithin,
    (c _ v _ hx).tendsto.eventually (lt_mem_nhds t)] with u hu j
  exact ((s _ hu).lt_iff_lt (h _ hu).1 v).mp ((h u hu).2.trans_lt (mem_Ioi.mp j))

theorem shape_calibration (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (u : E < m) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      0 < R t ∧ (orbital (dilate (fermiShape z t) (R t)) m).E = E ∧
      ∀ s : ℝ, 0 < s → (orbital (dilate (fermiShape z t) s) m).E = E → s = R t := by
  let F := fun t s => (orbital (dilate (fermiShape z t) s) m).E
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃! s, 0 < s ∧ F t s = E := by
    have g := shape_total hz ht.1
    exact dilation_calibration _ hm (by rwa [g]) (by rwa [g]) (shape_no_core hz ht.1)
      (by rwa [g]) u
  choose! R p using (fun t ht => (h t ht).exists)
  refine ⟨R, continuous_positive_level (F := F) p (fun y hy => ?_) (fun t ht => ?_),
    fun t ht => ⟨(p t ht).1, (p t ht).2, fun _ hs e => (h t ht).unique ⟨hs, e⟩ (p t ht)⟩⟩
  · exact field_continuous (fun t => dilate (fermiShape z t) y) hm hz hu
      (fun _ ht => by rw [dilate_total, shape_total hz ht.1])
      (fun _ hr => shape_path hz continuousOn_const (fun _ _ => hy) hr)
  have g := shape_total hz ht.1
  exact (dilation_energy _ hm (by rwa [g]) (by rwa [g]) (shape_no_core hz ht.1)).2.1

end Zitter.BoundElectron
