/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpatial

/-!
# A radius sensitive to charge in the tails
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z r t : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Weighting the volume density by the distance from a comparison
radius gives the same sign on both sides of that radius. -/
theorem Fits.radius_pivot (f : Fits m z V a) (ht : 0 < t) (hr : 0 < r) :
    missing z V r * density a.P a.Q r -
        spatialPair a a t * (missing z V r * r ^ 2 - t * (missing z V r * r)) ≤
      t * ((V r - point z r) * density a.P a.Q r) := by
  have j := (f.spatial_decreasing f).antitoneOn
  have k : (r - t) * (spatialPair a a r - spatialPair a a t) ≤ 0 := by
    rcases le_total r t with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (j hr ht h))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (j ht hr h))
  have l : 0 ≤ missing z V r := (missing_strength hr (f.bounds _ hr)).1
  rw [← sub_nonpos]
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg l hr.le) k)
  unfold spatialPair mixed density point missing effective
  field_simp
  ring

/-- For any positive spherical source, the mean missing charge divided
by the energy shift in mass units is at most m M3 / (2 M2). The product
form remains valid for a pure point. No compact support is required. -/
theorem tail_radius (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (ht : 0 < t)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (r : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ 2 * t * (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)) :
    let a := orbital μ m
    missed (μ.real univ) (shells μ) a.P a.Q ≤ m * t * finiteShift μ m := by
  let a := orbital μ m
  let W := missing (μ.real univ) (shells μ)
  have f := orbital_spec μ hm hz hu
  have b := natural_missing μ (by decide) i
  have c := natural_missing μ (by decide) j
  norm_num at b c
  let C := spatialPair a a t
  have nc : 0 ≤ C := div_nonneg (f.pair_pos f ht).le (sq_nonneg _)
  have d := b.1.integrable.const_mul t
  have e : IntegrableOn (fun r => W r * r ^ 2 - t * (W r * r)) (Ioi 0) := c.1.integrable.sub d
  have u := e.integrable.const_mul C
  have v := f.radial.missed_int f.localized f.bounds f.concave
  have h := f.radial.state_lower f.regular f.localized hz hu f.energy f.source
    ((v.integrable.sub u).div_const t) (fun r hr =>
      (div_le_iff₀ ht).mpr ((f.radius_pivot ht hr).trans_eq (mul_comm _ _)))
  unfold W at h u
  simp only [Pi.sub_apply] at h
  rw [integral_div, div_le_iff₀ ht, integral_sub v u, integral_const_mul, integral_sub c.1 d,
    integral_const_mul, b.2, c.2] at h
  have k : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) / 12 - t * ((∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) / 6) ≤ 0 := by
    linarith only [r]
  dsimp only
  rw [missed, div_le_iff₀ (f.radial.weight_pos f.regular f.localized), finiteShift,
    show m * t * ((orbital μ m).E / m - root (μ.real univ)) =
      ((orbital μ m).E - m * root (μ.real univ)) * t by field_simp]
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos nc k]

end Zitter.BoundElectron
