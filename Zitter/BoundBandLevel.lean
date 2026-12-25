/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTuneTwo

/-!
# Continuity and strict comparison under bounded changes of the field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

variable {Z' z' : ℝ}

def bandLevel (k : ℝ) (V : ℝ → ℝ) := sInf (channelLevels k V)

theorem ForceBand.level (v : ForceBand Z z V) (hk : k ≤ -1 ∨ 1 ≤ k) :
    IsLeast (channelLevels k V) (bandLevel k V) ∧ bandLevel k V ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨E,i,j,_⟩ := v.minimum hk
  rw [bandLevel,j.csInf_eq]
  exact ⟨j,i⟩

theorem band_point_level (hk : k ≤ -1 ∨ 1 ≤ k) (hq : 0 < q) (qu : q < 1) :
    bandLevel k (point q) = channelEnergy (singleShell q 0) k :=
  (point_least hk hq qu).csInf_eq

theorem ForceBand.strict (v : ForceBand Z z V) (w : ForceBand Z' z' W)
    (hk : k ≤ -1 ∨ 1 ≤ k) (a : ∀ r, 0 < r → V r ≤ W r)
    (b : ∃ r, 0 < r ∧ V r < W r) :
    bandLevel k V < bandLevel k W := by
  have d := v.order w hk a (v.level hk).1 (w.level hk).1
  obtain ⟨r,hr,x⟩ := b
  exact d.1.lt_of_ne (fun e => x.ne (d.2 e (mem_Ioi.mpr hr)))

theorem ForceBand.stable (v : ForceBand Z z V) (w : ForceBand Z' z' W)
    (hk : k ≤ -1 ∨ 1 ≤ k) (a : ∀ r, 0 < r → |V r - W r| ≤ c) :
    |bandLevel k V - bandLevel k W| ≤ c := by
  have b := v.shift (d₀ := c) w hk (fun r hr => by linarith only [(abs_le.mp (a r hr)).2])
    (v.level hk).1 (w.level hk).1
  have d := w.shift (d₀ := c) v hk (fun r hr => by linarith only [(abs_le.mp (a r hr)).1])
    (w.level hk).1 (v.level hk).1
  exact abs_le.mpr ⟨by linarith only [d.1],by linarith only [b.1]⟩

theorem band_continuous {X : Type*} [TopologicalSpace X] {U : X → ℝ → ℝ}
    {d : X → X → ℝ} (v : ∀ x, ForceBand Z z (U x)) (hk : k ≤ -1 ∨ 1 ≤ k)
    (a : ∀ x y r, 0 < r → |U x r - U y r| ≤ d x y)
    (c : ∀ y, Continuous fun x => d x y) (p : ∀ y, d y y = 0) :
    Continuous fun x => bandLevel k (U x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have u := (c x).continuousAt (x := x) |>.tendsto
  simp only [p] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards with y
  rw [Real.dist_eq]
  exact (v y).stable (v x) hk (a y x)

end Zitter.BoundElectron
