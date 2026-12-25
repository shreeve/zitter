/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngleAverage
import Zitter.BoundTinArithmetic

/-!
# A tail-sensitive radius inferred from two static shifts
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B t : ℝ}

/-- A lower bound on the magnetic shift for small energy shifts.
The electric moment ratio is bounded by 2t. No radius calibration,
support, smoothness, or cutoff is assumed. -/
theorem tail_test (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (ht : 0 < t) (hB : B ≠ 0)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (r : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ 2 * t * (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ))
    (hg : 0.931 ≤ root (μ.real univ))
    (bd : finiteShift μ m ≤ (μ.real univ) ^ 2 * 0.0000285) :
    let z := μ.real univ
    let Δ := finiteShift μ m
    let b := 3 / 4 * (magneticG μ B m - diracG z)
    (0.5 + root z - 0.00632 - 1.00005 * z * (m * t)) * Δ ≤
      (0.5 + 6.25 * Δ / (1 - root z) - Δ) * b := by
  have f := orbital_spec μ hm hz hu
  have v := f.radial.charge_virial f.regular f.localized hm f.bounds f.concave
  have w := f.angle_average hg bd
  have a := mul_le_mul_of_nonneg_left (tail_radius μ hm hz hu ht i j r)
    (show 0 ≤ 1.00005 * μ.real univ by positivity)
  have b : 3 / 4 * (magneticG μ B m - diracG (μ.real univ)) =
      betaMean (orbital μ m).P (orbital μ m).Q - root (μ.real univ) := by
    rw [← f.radial.inferred_mean f.regular f.localized hm hB]
    unfold magneticG inferred diracG
    ring
  dsimp only
  rw [b]
  unfold finiteShift at *
  linarith only [v, w, a]

/-- For the low tin magnetic entry, finite moments force a mean
radius weighted by squared distance strictly greater than 50 fm
when the reduced Compton length is at least 386.15 fm. -/
theorem tin_tail_radius (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hB : B ≠ 0)
    (hc : μ.real univ ∈ Icc 0.36485 0.36488)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (j : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 3) μ)
    (u : finiteShift μ m ∈ Icc 0.000003782 0.000003790)
    (v : magneticG μ B m - diracG (μ.real univ) ≤ 0.00001412) :
    50 / (386.15 * m) * (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) < (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) := by
  let z := μ.real univ
  let Δ := finiteShift μ m
  let b := 3 / 4 * (magneticG μ B m - diracG z)
  obtain ⟨hz, hs, l, k⟩ := tin_coupling hc.1 hc.2
  have hu := (subcritical hz hs).1
  have f := orbital_spec μ hm hz hu
  have nb : 0 ≤ b := mul_nonneg (by norm_num) (sub_nonneg.mpr
    (one_probe_probability μ hz hu hm f.above hB f.cartesian f.regular f.pos).2.1)
  have ub : b ≤ 3 / 4 * 0.00001412 := mul_le_mul_of_nonneg_left v (by norm_num)
  have nd : 0 < Δ := lt_of_lt_of_le (by norm_num) u.1
  have h : 6.25 * Δ / (1 - root z) ≤ 0.000345 := by
    rw [div_le_iff₀ (sub_pos.mpr (root_lt_one hz hu))]
    unfold Δ
    linarith only [k, u.2]
  have bd : finiteShift μ m ≤ (μ.real univ) ^ 2 * 0.0000285 := by
    linarith only [u.2, pow_le_pow_left₀ (by norm_num) hc.1 2]
  by_contra! ne
  let t := 25 / (386.15 * m)
  rw [show 50 / (386.15 * m) = 2 * t by unfold t; ring] at ne
  have c := tail_test μ hm hz hu (show 0 < t by unfold t; positivity) hB i j ne
    (by linarith only [l]) bd
  have a : 0.5 + 0.931 - 0.00632 - 1.00005 * 0.36488 * (25 / 386.15) ≤
      0.5 + root z - 0.00632 - 1.00005 * z * (m * t) := by
    rw [show m * t = 25 / 386.15 by unfold t; field_simp]
    unfold z
    linarith only [hc.2, l]
  have x := (mul_le_mul_of_nonneg_right a nd.le).trans c
  change (0.5 + 0.931 - 0.00632 - 1.00005 * 0.36488 * (25 / 386.15)) * Δ ≤
    (0.5 + 6.25 * Δ / (1 - root z) - Δ) * b at x
  have y : 0.000003782 ≤ Δ := u.1
  linarith only [x, y, mul_le_mul_of_nonneg_right h nb, mul_nonneg nd.le nb, ub]

end Zitter.BoundElectron
