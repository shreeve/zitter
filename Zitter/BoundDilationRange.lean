/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDilution

/-!
# The range of energies obtained by changing the size of a source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

/-- To compare with zero potential, add an arbitrarily small point charge
to both sides. This avoids ever postulating a state at threshold. -/
theorem vanishing_field {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (X : ι → Measure ℝ≥0) [∀ i, IsFiniteMeasure (X i)]
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (h : ∀ i, (X i).real univ = z)
    (p : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (X i) r) l (𝓝 0)) :
    Tendsto (fun i => (orbital (X i) m).E) l (𝓝 m) := by
  have f (i : ι) := orbital_spec (X i) hm (by rwa [h]) (by rwa [h])
  refine tendsto_order.mpr ⟨?_, fun y hy => Eventually.of_forall (fun i => (f i).bound.trans hy)⟩
  intro y hy
  have c : Continuous (fun x => m * root x) := by unfold root; fun_prop
  have d : y < m * root 0 := by simpa [root] using hy
  obtain ⟨x, hx, a, b⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 - z from mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hu))).and
      (c.continuousWithinAt.eventually (lt_mem_nhds d)))).exists
  let ν := singleShell x 0
  let Y := fun i => X i + ν
  have n : ν.real univ = x := single_total hx.le _
  have w : z + x < 1 := by linarith
  have k : x < 1 := by linarith
  have e (i : ι) : (Y i).real univ = z + x := by rw [add_charge, h, n]
  have j : Tendsto (fun i => (orbital (Y i) m).E) l (𝓝 (orbital ν m).E) := by
    refine field_limit Y ν hm (by rwa [n]) (by rw [n]; linarith) w
      (Eventually.of_forall fun i => by rw [e]; exact ⟨by positivity, le_rfl⟩) ?_
    intro r hr
    have t := (p r hr).add_const (shells ν r)
    rw [zero_add] at t
    exact t.congr' (Eventually.of_forall fun i => (add_field (X i) ν hr).symm)
  have t : (orbital ν m).E = m * root x := by
    simpa only [ν, shellEnergy, Real.toNNReal_zero] using shell_zero hm hx k
  filter_upwards [j.eventually (lt_mem_nhds (b.trans_eq t.symm))] with i hi
  have g := orbital_spec (Y i) hm (by rw [e]; positivity) (by rwa [e])
  exact lt_of_lt_of_le hi (g.potential_order (f i) (fun r hr => by
    rw [add_field _ _ hr]
    exact add_le_of_nonpos_right (shells_above_point ν _ hr).2))

theorem dilation_energy (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (h : μ {0} = 0) :
    let F := fun s => (orbital (dilate μ s) m).E
    ContinuousOn F (Ici 0) ∧ StrictMonoOn F (Ioi 0) ∧
      F 0 = m * root (μ.real univ) ∧ Tendsto F atTop (𝓝 m) := by
  intro F
  have i : μ (Ioi 0) ≠ 0 := by
    intro g
    have x : μ univ = 0 := by
      rw [show (univ : Set ℝ≥0) = {0} ∪ Ioi 0 by
        ext r; simp]
      exact measure_union_null h g
    exact hz.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr x)
  refine ⟨field_continuous (dilate μ) hm hz hu (fun _ _ => dilate_total _ _)
    (fun r hr => (dilation_continuous μ hr).continuousOn), ?_, ?_,
    vanishing_field (dilate μ) hm hz hu (dilate_total μ) (fun _ hr => dilution_vanishes h hr)⟩
  · intro x hx y hy j
    have u := fractional_increase μ hz hu i (mul_pos hx hm) (mul_pos hy hm)
      (mul_lt_mul_of_pos_right j hm)
    change finiteShift μ (x * m) < finiteShift μ (y * m) at u
    rw [← shift_dilate μ hz hu hx hm, ← shift_dilate μ hz hu hy hm, finiteShift, finiteShift,
      dilate_total, dilate_total, sub_lt_sub_iff_right] at u
    exact (div_lt_div_iff_of_pos_right hm).mp u
  unfold F
  rw [dilate_zero]
  simpa only [shellEnergy, Real.toNNReal_zero] using shell_zero hm hz hu

theorem dilation_calibration (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (h : μ {0} = 0)
    (a : m * root (μ.real univ) < E) (b : E < m) :
    ∃! R : ℝ, 0 < R ∧ (orbital (dilate μ R) m).E = E := by
  obtain ⟨c, j, v, f⟩ := dilation_energy μ hm hz hu h
  obtain ⟨u, i, k⟩ := ((eventually_gt_atTop (0 : ℝ)).and (f.eventually (lt_mem_nhds b))).exists
  obtain ⟨R, hR, g⟩ := intermediate_value_Icc i.le (c.mono Icc_subset_Ici_self)
    (show E ∈ Icc (orbital (dilate μ 0) m).E (orbital (dilate μ u) m).E from
      ⟨(v.trans_lt a).le, (mem_Ioi.mp k).le⟩)
  have p := hR.1.lt_of_ne (fun e => a.ne (v.symm.trans (by rwa [e])))
  exact ⟨R, ⟨p, g⟩, fun _ k => j.injOn k.1 p (k.2.trans g.symm)⟩

end Zitter.BoundElectron
