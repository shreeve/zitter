/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEndpointPath

/-!
# Following a fixed 1s energy along the two-shell family
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z E R H : ℝ}

theorem continuous_level {w : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {D : Set ℝ}
    (h : ∀ x ∈ D, w x ∈ Icc 0 z ∧ F x (w x) = E)
    (c : ∀ y ∈ Icc 0 z, ContinuousOn (fun x => F x y) D)
    (s : ∀ x ∈ D, StrictMonoOn (F x) (Icc 0 z)) :
    ContinuousOn w D := by
  intro x hx
  obtain ⟨a, b⟩ := h x hx
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    rcases lt_or_ge y 0 with i|i
    · filter_upwards [self_mem_nhdsWithin] with u hu using i.trans_le (h _ hu).1.1
    have v : y ∈ Icc 0 z := ⟨i, (hy.trans_le a.2).le⟩
    have t := (s _ hx v a hy).trans_eq b
    filter_upwards [self_mem_nhdsWithin,
      (c _ v _ hx).tendsto.eventually (gt_mem_nhds t)] with u hu j
    exact (s _ hu).lt_iff_lt v (h _ hu).1 |>.mp ((mem_Iio.mp j).trans_eq (h u hu).2.symm)
  intro y hy
  rcases lt_or_ge z y with i|i
  · filter_upwards [self_mem_nhdsWithin] with u hu using (h _ hu).1.2.trans_lt i
  have v : y ∈ Icc 0 z := ⟨(a.1.trans_lt hy).le, i⟩
  have t := b.symm.trans_lt (s _ hx a v hy)
  filter_upwards [self_mem_nhdsWithin,
    (c _ v _ hx).tendsto.eventually (lt_mem_nhds t)] with u hu j
  exact ((s _ hu).lt_iff_lt (h _ hu).1 v).mp ((h u hu).2.trans_lt (mem_Ioi.mp j))

theorem tune_weight (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (l : m * root z < E)
    (p : 0 < H) (i : E ≤ shellEnergy m z H) :
    ∃ w ∈ Ioc 0 z, (orbital (endpoints z w H.toNNReal) m).E = E := by
  let F := fun w => (orbital (endpoints z w H.toNNReal) m).E
  have c : ContinuousOn F (Icc 0 z) :=
    endpoint_continuous (R := fun _ => H) (w := id) hm hz hu (fun _ _ => p)
      (fun _ h => h) continuousOn_const continuousOn_id
  have a : F 0 < E := by
    have v : endpoints z 0 H.toNNReal = singleShell z 0 := by simp [endpoints, singleShell]
    unfold F
    rw [v]
    simpa only [shellEnergy, Real.toNNReal_zero] using (shell_zero hm hz hu).trans_lt l
  have b : E ≤ F z := by simpa [F, endpoints, shellEnergy, singleShell] using i
  obtain ⟨w, u, e⟩ := intermediate_value_Icc hz.le c (show E ∈ Icc (F 0) (F z) from ⟨a.le, b⟩)
  exact ⟨w, ⟨u.1.lt_of_ne (fun h => a.ne (h.symm ▸ e)), u.2⟩, e⟩

/-- Hold the energy fixed from the pure shell out to arbitrarily large
outer radius. At each radius only one charge split works. -/
theorem tune_path (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Ici R) ∧ w R = z ∧
      ∀ H, R ≤ H → w H ∈ Ioc 0 z ∧ (orbital (endpoints z (w H) H.toNNReal) m).E = E := by
  have t (H : ℝ) (i : R ≤ H) := tune_weight hm hz hu l (p.trans_le i)
    (e.ge.trans (shell_rises hm hz hu |>.monotoneOn p.le (p.trans_le i).le i))
  choose! w v using t
  let F := fun H : ℝ => fun x => (orbital (endpoints z x H.toNNReal) m).E
  have b (H : ℝ) (h : H ∈ Ici R) : StrictMonoOn (F H) (Icc 0 z) :=
    endpoints_strict hm hz hu (by rw [Real.coe_toNNReal _ (p.trans_le h).le]; exact p.trans_le h)
  refine ⟨w, continuous_level (F := F) (z := z) (E := E) (fun x hx => ?_) ?_ b, ?_, v⟩
  · exact ⟨⟨(v _ hx).1.1.le, (v _ hx).1.2⟩, (v _ hx).2⟩
  · intro y hy
    exact endpoint_continuous (R := id) (w := fun _ => y) hm hz hu
      (fun _ h => p.trans_le h) (fun _ _ => hy) continuousOn_id continuousOn_const
  have a := v R le_rfl
  refine (b R (mem_Ici.mpr le_rfl)).injOn ⟨a.1.1.le, a.1.2⟩ ⟨hz.le, le_rfl⟩ (a.2.trans ?_)
  simpa [F, endpoints, shellEnergy, singleShell] using e.symm

end Zitter.BoundElectron
