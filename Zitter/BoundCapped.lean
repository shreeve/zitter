/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCompress

/-!
# A model-independent lower bound on the magnetic response by a capped moment
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

theorem cap_identity (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (p : 0 < H) :
    (∫ R : ℝ≥0, (min H (R : ℝ)) ^ 2 ∂μ) =
      6 * volumeExcess μ H - 2 * H ^ 3 * (shells μ H - point (μ.real univ) H) := by
  have k : (fun R : ℝ≥0 => min H (R : ℝ) ^ 2) =
      fun R => shellArea H R - 2 * H ^ 2 + 2 * H ^ 3 * (max H (R : ℝ))⁻¹ := by
    ext R
    rcases le_total H (R : ℝ) with h|h
    · rw [area_inside p h, min_eq_left h, max_eq_right h, div_eq_mul_inv]
      ring
    rw [area_outside h, min_eq_right h, max_eq_left h]
    field_simp
    ring
  have i : Integrable (fun R => shellArea H R - 2 * H ^ 2) μ :=
    (area_int μ p).sub (integrable_const _)
  rw [k, integral_add i
    ((shell_int μ p).const_mul _), integral_const_mul,
    integral_sub (area_int μ p) (integrable_const _), integral_const, smul_eq_mul]
  unfold volumeExcess shells point
  field_simp
  ring

theorem compress_lower (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (p : 0 < H) :
    let a := orbital μ m
    let C := radialLaw a.P a.Q H / H ^ 2
    C * volumeExcess μ H ≤ a.E - m * root (μ.real univ) ∧
    C * (2 * volumeExcess μ H - H ^ 3 * (shells μ H - point (μ.real univ) H)) ≤
      m * betaMean a.P a.Q - a.E := by
  intro a C
  have f := orbital_spec μ hm hz hu
  have w (s : ℝ) (l : 0 ≤ s) (u : s ≤ 1) :
      C * (volumeExcess μ H - volumeExcess (dilate μ s) H) ≤
        a.E - (orbital (dilate μ s) m).E := by
    have g := orbital_spec (dilate μ s) hm (by rwa [dilate_total]) (by rwa [dilate_total])
    rw [dilate_total] at g
    exact f.volume_lower g (dilate_total _ _).symm (fun _ hr => compress_field μ l u hr) p
  constructor
  · have t := w 0 le_rfl zero_le_one
    have e : (orbital (singleShell (μ.real univ) 0) m).E = m * root (μ.real univ) := by
      simpa only [shellEnergy, Real.toNNReal_zero] using shell_zero hm hz hu
    have j : volumeExcess (singleShell (μ.real univ) 0) H = 0 := by
      rw [volumeExcess, single_eval hz.le, area_outside (by simpa using p.le)]
      norm_num
    rwa [dilate_zero, j, sub_zero, e] at t
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((compress_derivative μ p).const_mul C)).1
  have i := (hasDerivAt_iff_tendsto_slope_left_right.mp (compress_energy μ hm hz hu)).1
  apply le_of_tendsto_of_tendsto h i
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs j
  have d := mem_Iio.mp hs
  have e : dilate μ 1 = μ := by simp [dilate]
  rw [slope_comm, slope_comm (fun s => (orbital (dilate μ s) m).E),
    slope_def_field, slope_def_field]
  simp only [e, ← mul_sub]
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr d)).mpr (w s (mem_Ioi.mp j).le d.le)

/-- One measurement of the 1s magnetic shift bounds the second moment
truncated at *any* radius H. The mass, charge and field are nondegenerate.
No moment, absolute continuity or approximation of the source is assumed. -/
theorem capped_magnetism (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) (p : 0 < H) :
    let a := orbital μ m
    radialLaw a.P a.Q H / H ^ 2 * (∫ R : ℝ≥0, (min H (R : ℝ)) ^ 2 ∂μ) ≤
      3 / 2 * m * (magneticG μ B m - diracG (μ.real univ)) := by
  intro a
  obtain ⟨x, y⟩ := compress_lower μ hm hz hu p
  rw [cap_identity μ p, magnetic_derivative μ hm hz hu hB, (mass_derivative μ hm hz hu).deriv,
    diracG]
  unfold a
  linarith only [x, y]

end Zitter.BoundElectron
