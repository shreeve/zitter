/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundVolumeOrder

/-!
# The largest possible finite-size energy shift at fixed rms radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m r : ℝ} {A R : ℝ≥0}

theorem area_tangent_inner (hr : 0 < r) (h : r ≤ (A : ℝ)) (v : r ≤ (R : ℝ)) :
    shellArea r R ≤ shellArea r A +
      (r / A) ^ 3 * ((R : ℝ) ^ 2 - (A : ℝ) ^ 2) := by
  have u := hr.trans_le h
  have w := hr.trans_le v
  rw [area_inside hr h, area_inside hr v]
  apply sub_nonneg.mp
  rw [show 3 * r ^ 2 - 2 * r ^ 3 / A + (r / A) ^ 3 * ((R : ℝ) ^ 2 - (A : ℝ) ^ 2) -
      (3 * r ^ 2 - 2 * r ^ 3 / R) =
      (r / A) ^ 3 * ((R : ℝ) - A) ^ 2 * ((R : ℝ) + 2 * A) / R by
        field_simp
        ring]
  positivity

/-- A supporting line in squared radius, including both sides of the join. -/
theorem area_tangent (hr : 0 < r) (A : ℝ≥0) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ R : ℝ≥0, shellArea r R ≤ shellArea r A +
      d * ((R : ℝ) ^ 2 - (A : ℝ) ^ 2) := by
  rcases le_total (A : ℝ) r with h|h
  · refine ⟨1, zero_le_one, fun R => ?_⟩
    rw [area_outside h]
    linarith only [area_le_sq hr R]
  refine ⟨(r / A) ^ 3, by positivity, fun R => ?_⟩
  rcases le_total r (R : ℝ) with v|v
  · exact area_tangent_inner hr h v
  let x : ℝ≥0 := ⟨r, hr.le⟩
  have i := area_tangent_inner (R := x) hr h le_rfl
  rw [area_outside (show (x : ℝ) ≤ r from le_rfl)] at i
  have j : (r / (A : ℝ)) ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (hr.trans_le h)).mpr h)
  have t : (R : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ (NNReal.coe_nonneg R) v _
  rw [area_outside v]
  linarith only [i, mul_le_mul_of_nonneg_right j (sub_nonneg.mpr t)]

theorem rms_area (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (h : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (A : ℝ) ^ 2) :
    volumeExcess μ r ≤ volumeExcess (singleShell (μ.real univ) A) r := by
  obtain ⟨d, hd, l⟩ := area_tangent hr A
  have j : Integrable (fun R : ℝ≥0 => d * ((R : ℝ) ^ 2 - (A : ℝ) ^ 2)) μ :=
    (i.sub (integrable_const ((A : ℝ) ^ 2))).const_mul d
  have u := integral_mono (area_int μ hr) ((integrable_const (shellArea r A)).add j) l
  simp only [Pi.add_apply] at u
  rw [integral_add (integrable_const _) j, integral_const_mul,
    integral_sub i (integrable_const _), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul] at u
  rw [volumeExcess, volumeExcess, single_eval measureReal_nonneg]
  linarith only [u, mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr h)]

theorem rms_equal (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (ha : 0 < (A : ℝ))
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (h : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (A : ℝ) ^ 2)
    (e : volumeExcess μ A = volumeExcess (singleShell (μ.real univ) A) A) :
    μ = singleShell (μ.real univ) A := by
  rw [volumeExcess, volumeExcess, single_eval measureReal_nonneg, area_outside le_rfl] at e
  have u := integral_mono (area_int μ ha) i (area_le_sq ha)
  have k := (integral_eq_iff_of_ae_le (area_int μ ha) i
    (Eventually.of_forall (area_le_sq ha))).mp (by linarith only [u, h, e])
  have v : ∀ᵐ R : ℝ≥0 ∂μ, (R : ℝ) ≤ A := by
    filter_upwards [k] with R t using (area_sq_eq ha R).mp t
  have j := (integral_eq_iff_of_ae_le i (integrable_const ((A : ℝ) ^ 2)) (by
    filter_upwards [v] with R t using pow_le_pow_left₀ (NNReal.coe_nonneg R) t 2)).mp (by
      rw [integral_const, smul_eq_mul]
      linarith only [u, h, e])
  apply single_eq_of_ae
  filter_upwards [j] with R t
  change (R : ℝ) ^ 2 = (A : ℝ) ^ 2 at t
  exact NNReal.coe_injective (by nlinarith [NNReal.coe_nonneg R])

/-- Among all nonnegative spherical charge measures whose rms radius is at most
A, a single thin shell at radius A maximizes the static 1s energy, uniquely.
In particular this holds at fixed rms radius, without a charge-density ansatz. -/
theorem sharp_rms_ceiling (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (ha : 0 < (A : ℝ))
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (h : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (A : ℝ) ^ 2) :
    let ν := singleShell (μ.real univ) A
    (orbital μ m).E ≤ (orbital ν m).E ∧ ((orbital μ m).E = (orbital ν m).E ↔ μ = ν) := by
  have t := volume_order μ (singleShell (μ.real univ) A) hm hz hu (single_total hz.le A)
    (fun _ hr => rms_area μ hr i h)
  exact ⟨t.1, fun e => rms_equal μ ha i h (t.2 e _ ha),
    fun e => congrArg (fun v => (orbital v m).E) e⟩

end Zitter.BoundElectron
