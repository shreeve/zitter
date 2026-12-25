/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenPair

/-!
# Strict comparison for two attractive screened fields
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

variable {z' Z' : ℝ}

theorem screen_point (hz : 0 < z) (hu : z < 1) : Screened z z (point z) := by
  simpa [Measure.real,shield_zero] using
    (shielded (μ := 0) (Z := z) (by simp) (by simpa [Measure.real] using hz) hu)

theorem point_least (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    IsLeast (channelLevels k (point z)) (channelEnergy (singleShell z 0) k) := by
  have t := single_total hz.le 0
  have i := (channel_minimum (singleShell z 0) hk (by rwa [t]) (by rwa [t])).1
  have w : channelLevels k (shells (singleShell z 0)) = channelLevels k (point z) := by
    ext E
    constructor
    · rintro ⟨p,P,Q,h,l⟩
      exact ⟨p,P,Q,h.change_source (shells_atom z hz),l⟩
    rintro ⟨p,P,Q,h,l⟩
    exact ⟨p,P,Q,h.change_source (shells_atom z hz).symm,l⟩
  rwa [w] at i

theorem ForceBand.shift {d₀ : ℝ} (v : ForceBand Z z V) (w : ForceBand Z' z' W)
    (hk : k ≤ -1 ∨ 1 ≤ k) (a : ∀ r, 0 < r → V r ≤ W r + d₀)
    (i : IsLeast (channelLevels k V) E) (j : IsLeast (channelLevels k W) e) :
    E - d₀ ≤ e ∧ (E - d₀ = e → EqOn V (fun r => W r + d₀) (Ioi 0)) := by
  obtain ⟨x,hx,l,P,Q,h,b,p⟩ := v.minimum hk
  obtain ⟨y,hy,m,A,D,f,c,o⟩ := w.minimum hk
  rw [i.unique l,j.unique m]
  let Y := fun r => Q r / P r
  let H := fun r => W r + d₀ - V r
  let L := 4 + 4 * (1 + 2 * |k|) / z
  have u (r : ℝ) (hr : 0 < r) : |Y r| ≤ L := v.ratio_bound h b hx.1 p hr
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt Y ((1 + Y r ^ 2) * (x - d₀ - W r + spinTurn k r (Y r) + H r)) r := by
    refine (h.turn hr (p _ hr).1).congr_deriv ?_
    unfold H Y
    ring
  have t := f.trial_phase_of c (fun r hr => (w.box r hr).2) (by linarith only [hy.1])
    (fun _ hr => (o _ hr).1) (fun _ hr => (d _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => (d _ hr).hasDerivWithinAt) (fun r hr => sub_nonneg.mpr (a r hr))
    (trial_end c.leftP (a := L) (by
      filter_upwards [self_mem_nhdsWithin] with r hr using u r hr))
    (trial_end c.rightP (a := L) (by
      filter_upwards [eventually_gt_atTop 0] with r hr using u r hr))
  exact ⟨t.1,fun e _ hr => (sub_eq_zero.mp (t.2 e.symm _ hr)).symm⟩

theorem ForceBand.order (v : ForceBand Z z V) (w : ForceBand Z' z' W)
    (hk : k ≤ -1 ∨ 1 ≤ k) (a : ∀ r, 0 < r → V r ≤ W r)
    (i : IsLeast (channelLevels k V) E) (j : IsLeast (channelLevels k W) e) :
    E ≤ e ∧ (E = e → EqOn V W (Ioi 0)) := by
  simpa using v.shift (d₀ := 0) w hk (by simpa) i j

theorem Screened.only_center (v : Screened Z z V) (h : EqOn V (point q) (Ioi 0)) : Z = q := by
  apply tendsto_nhds_unique v.core
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have u := mem_Ioi.mp hr
  rw [effective,h hr,point]
  field_simp

theorem ForceBand.sandwich (v : ForceBand Z z V) (hk : k ≤ -1 ∨ 1 ≤ k)
    (i : IsLeast (channelLevels k V) E) :
    channelEnergy (singleShell Z 0) k ≤ E ∧ E ≤ channelEnergy (singleShell z 0) k ∧
      (channelEnergy (singleShell Z 0) k = E → EqOn V (point Z) (Ioi 0)) ∧
      (E = channelEnergy (singleShell z 0) k → EqOn V (point z) (Ioi 0)) := by
  have t := v.strength.trans_lt v.subcritical
  have a := (screen_point v.pos v.subcritical).toForceBand.order v hk
    (fun _ hr => (v.bound _ hr).1) (point_least hk v.pos v.subcritical) i
  have b := v.order (screen_point v.tail t).toForceBand hk
    (fun _ hr => (v.bound _ hr).2) i (point_least hk v.tail t)
  exact ⟨a.1,b.1,fun x => (a.2 x).symm,b.2⟩

end Zitter.BoundElectron
