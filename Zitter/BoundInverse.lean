/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundThin

/-!
# The exact inverse problem for one static binding energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z r E : ℝ} {A : ℝ≥0}

theorem shell_cap (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    let p := 2 * root z
    shellEnergy m z r ≤ m * root z + z * r ^ p / (p * (p + 1)) / radialMass m z := by
  let μ := singleShell z r.toNNReal
  have t : μ.real univ = z := single_total hz.le _
  have f := orbital_spec μ hm (by rwa [t]) (by rwa [t])
  have v := root_pos hz hu
  have p : 0 < 2 * root (μ.real univ) := by rw [t]; positivity
  have d := missing_moment μ p (single_int _ _ _)
  have i := f.radial.energy_integral f.regular f.source f.pos hm f.charge f.subcritical
    f.floor f.bound f.bounds d.1
  rw [d.2, t, electricMoment, single_eval hz.le, Real.coe_toNNReal _ hr.le] at i
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ (radialMass_pos hm hz hu)).mpr i)

theorem shell_continuous (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    ContinuousOn (shellEnergy m z) (Ici 0) := by
  intro R hR
  rcases (mem_Ici.mp hR).eq_or_lt with d|d
  · subst R
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, shell_zero hm hz hu]
    let p := 2 * root z
    let G := fun x => m * root z + z * x ^ p / (p * (p + 1)) / radialMass m z
    have a : 0 < p := mul_pos two_pos (root_pos hz hu)
    have c : ContinuousAt G 0 := continuousAt_const.add
      (((continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr a.le))).div_const
        _).div_const _)
    have j : Tendsto G (𝓝[>] 0) (𝓝 (m * root z)) := by
      simpa [G, Real.zero_rpow a.ne'] using (c.continuousWithinAt (s := Ioi 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using (shell_fit hm hz hu r).floor
    · filter_upwards [self_mem_nhdsWithin] with r hr using shell_cap hm hz hu hr
  · apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have c : ContinuousAt (fun r => z * |r⁻¹ - R⁻¹|) R := by have := d.ne'; fun_prop
    have u := c.tendsto
    simp only [sub_self, abs_zero, mul_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    filter_upwards [lt_mem_nhds d] with r hr
    rw [Real.dist_eq]
    exact shell_stable hm hz hu hr d

theorem shell_calibration (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (u : E < m) :
    ∃! R : ℝ, 0 < R ∧ shellEnergy m z R = E := by
  let B := z / (m - E)
  have p : 0 < B := div_pos hz (sub_pos.mpr u)
  have x : z / B = m - E := by unfold B; field_simp
  have t : E ∈ Icc (shellEnergy m z 0) (shellEnergy m z B) := by
    refine ⟨by rw [shell_zero hm hz hu]; exact l.le, ?_⟩
    linarith only [shell_shallow hm hz hu p, x]
  obtain ⟨R, h, b⟩ := intermediate_value_Icc p.le
    ((shell_continuous hm hz hu).mono Icc_subset_Ici_self) t
  have i : 0 < R := h.1.lt_of_ne (fun e => by
    rw [← e, shell_zero hm hz hu] at b
    exact l.ne b)
  exact ⟨R, ⟨i, b⟩, fun _ d => (shell_rises hm hz hu).injOn d.1.le h.1
    (d.2.trans b.symm)⟩

/-- For a specified 1s energy above the point value and below threshold,
there is a unique thin-shell radius R. The exact set of compatible positive
rms radii is [R,infinity). Every radius in that set is attained. -/
theorem inverse_radius (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (u : E < m) :
    ∃ R : ℝ, 0 < R ∧ shellEnergy m z R = E ∧
    ∀ A : ℝ≥0, 0 < (A : ℝ) →
      ((∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
        Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ ∧
        (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧
        IsLeast (levels m (shells μ)) E) ↔ R ≤ (A : ℝ)) := by
  obtain ⟨R, ⟨p, i⟩, _⟩ := shell_calibration hm hz hu l u
  refine ⟨R, p, i, fun A ha => ?_⟩
  rw [rms_energy_range hm hz hu ha, mem_Ioc, and_iff_right l]
  have k := (shell_rises hm hz hu).le_iff_le p.le ha.le
  rw [i, shellEnergy, Real.toNNReal_coe] at k
  exact k

end Zitter.BoundElectron
