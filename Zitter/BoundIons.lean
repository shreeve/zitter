/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLight
import Zitter.BoundCarbon

/-!
# Numerical error bars without a computed magnetic shift
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b d : ℝ} {P Q : ℝ → ℝ}

/-- Carbon. Assume an interval for inverse alpha and upper limits for the
second and third radius moments. The numerical ratios express radii in
reduced Compton units. There is no assumed energy or g shift. -/
theorem carbon_interval (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 6 / d)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (2.48 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (2.68 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    E / m - root z ≤ 1.032e-10 ∧ g - diracG z ≤ 4.128e-10 ∧
    -1.17e-13 < reducedShift z g (E / m) ∧ reducedShift z g (E / m) ≤ 0 ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor P Q spinUp) s - chance ref s| < 6.46e-7 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have zu : μ.real univ ≤ 0.043785 := by rw [z, div_le_iff₀ hd]; linarith
  have hs : 4 * (μ.real univ) ^ 2 < 3 := by nlinarith
  have v := carbon_point lo hi
  unfold diracG at v
  have ps : 1.99808 ≤ 2 * root (μ.real univ) := by rw [z]; linarith
  have dh : 0.0009589 ≤ 1 - root (μ.real univ) := by rw [z]; linarith
  apply light_ion (L := 0.04) (K := 8) (x := 0.0005625) (y := 0.0006078) (B := 1.834e-14)
    μ hz hs hm ha hb h reg pos i j a c zu ps dh <;> norm_num

/-- Silicon. Assume an interval for inverse alpha and upper limits for the
second and third radius moments. The numerical ratios express radii in
reduced Compton units. There is no assumed energy or g shift. -/
theorem silicon_interval (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 14 / d)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3.13 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (3.32 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    E / m - root z ≤ 5.29e-9 ∧ g - diracG z ≤ 2.116e-8 ∧
    -1.95e-11 < reducedShift z g (E / m) ∧ reducedShift z g (E / m) ≤ 0 ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor P Q spinUp) s - chance ref s| < 6.07e-6 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have zu : μ.real univ ≤ 0.102164 := by rw [z, div_le_iff₀ hd]; linarith
  have hs : 4 * (μ.real univ) ^ 2 < 3 := by nlinarith
  have v := silicon_point lo hi
  unfold diracG at v
  have ps : 1.98952 ≤ 2 * root (μ.real univ) := by rw [z]; linarith
  have dh : 0.005232 ≤ 1 - root (μ.real univ) := by rw [z]; linarith
  apply light_ion (L := 0.065) (K := 7) (x := 0.0016563) (y := 0.0017568) (B := 2.61e-12)
    μ hz hs hm ha hb h reg pos i j a c zu ps dh <;> norm_num

end Zitter.BoundElectron
