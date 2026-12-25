/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBand

/-!
# Two-sided predictions from charge radii alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b d : ℝ} {P Q : ℝ → ℝ}

/-- Carbon. Nuclear radii are expressed as ratios of lengths, with an
explicit lower and upper conversion for the reduced Compton wavelength.
No input magnetic or energy shift and no assumption of compact support. -/
theorem carbon_prediction (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 6 / d)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a₀ : μ.real univ * (2.46 / 386.17 / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (a₁ : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (2.48 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (2.68 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    E / m - root z ∈ Icc 9.9e-11 1.032e-10 ∧ g - diracG z ∈ Icc 3.95e-10 4.128e-10 ∧
    reducedShift z g (E / m) ∈ Ioc (-1.17e-13) (-3.67e-14) ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor P Q spinUp) s - chance ref s| < 6.46e-7 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have zl : 0.043784 ≤ μ.real univ := by rw [z, le_div_iff₀ hd]; linarith
  have zu : μ.real univ ≤ 0.043785 := by rw [z, div_le_iff₀ hd]; linarith
  have hs : 4 * (μ.real univ) ^ 2 < 3 := by nlinarith
  have v := carbon_point lo hi
  unfold diracG at v
  have ps : 1.99808 ≤ 2 * root (μ.real univ) := by rw [z]; linarith
  have dh : 0.0009589 ≤ 1 - root (μ.real univ) := by rw [z]; linarith
  obtain ⟨e, g, red, _, prob⟩ := carbon_interval μ lo hi z hm ha hb h reg pos i j a₁ c
  have k := central_enclosure (δ := 5.39e-8) (x := 0.00085)
    (C := 0.0003348) (A := 0.187) (B := 1.032e-10)
    (by norm_num) zl zu (by linarith) ps (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [centralBound]) (by norm_num)
  have f := lower_interval μ hz hs hm ha hb h reg pos i j a₀ c e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k.1 (by norm_num)
    (by linarith) k.2.1 k.2.2 (by norm_num) ps (by norm_num) dh
  have w := rounded_floors (y := 9.9e-11) (G := 3.95e-10) (L := 3.67e-14)
    (by norm_num) zl ps (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f.1 f.2 red (by norm_num [energyFloor]) (by norm_num) (by
      norm_num [residualFloor, chargeFloor])
  exact ⟨⟨w.1, e⟩, ⟨w.2.1, g⟩, ⟨red, w.2.2⟩, prob⟩

/-- Silicon. Nuclear radii are expressed as ratios of lengths, with an
explicit lower and upper conversion for the reduced Compton wavelength.
No input magnetic or energy shift and no assumption of compact support. -/
theorem silicon_prediction (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 14 / d)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a₀ : μ.real univ * (3.11 / 386.17 / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (a₁ : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3.13 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (3.32 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    E / m - root z ∈ Icc 4.65e-9 5.29e-9 ∧ g - diracG z ∈ Icc 1.85e-8 2.116e-8 ∧
    reducedShift z g (E / m) ∈ Ioc (-1.95e-11) (-5.05e-12) ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor P Q spinUp) s - chance ref s| < 6.07e-6 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have zl : 0.102162 ≤ μ.real univ := by rw [z, le_div_iff₀ hd]; linarith
  have zu : μ.real univ ≤ 0.102164 := by rw [z, div_le_iff₀ hd]; linarith
  have hs : 4 * (μ.real univ) ^ 2 < 3 := by nlinarith
  have v := silicon_point lo hi
  unfold diracG at v
  have ps : 1.98952 ≤ 2 * root (μ.real univ) := by rw [z]; linarith
  have dh : 0.005232 ≤ 1 - root (μ.real univ) := by rw [z]; linarith
  obtain ⟨e, g, red, _, prob⟩ := silicon_interval μ lo hi z hm ha hb h reg pos i j a₁ c
  have k := central_enclosure (δ := 5.08e-7) (x := 0.0025)
    (C := 0.004229) (A := 0.633) (B := 5.29e-9)
    (by norm_num) zl zu (by linarith) ps (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [centralBound]) (by norm_num)
  have f := lower_interval μ hz hs hm ha hb h reg pos i j a₀ c e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k.1 (by norm_num)
    (by linarith) k.2.1 k.2.2 (by norm_num) ps (by norm_num) dh
  have w := rounded_floors (y := 4.65e-9) (G := 1.85e-8) (L := 5.05e-12)
    (by norm_num) zl ps (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f.1 f.2 red (by norm_num [energyFloor]) (by norm_num) (by
      norm_num [residualFloor, chargeFloor])
  exact ⟨⟨w.1, e⟩, ⟨w.2.1, g⟩, ⟨red, w.2.2⟩, prob⟩

end Zitter.BoundElectron
