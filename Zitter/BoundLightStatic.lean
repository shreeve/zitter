/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExtremum

/-!
# Two light ions from the charge distribution alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m b d : ℝ}

/-- Carbon. No eigenfunction, energy, g value or nuclear shape supplied.
The third moment cap is a separate physical input. -/
theorem carbon_static (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 6 / d)
    (hm : 0 < m) (hb : b ≠ 0)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a₀ : μ.real univ * (2.46 / 386.17 / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (a₁ : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (2.48 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (2.68 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let a := orbital μ m
    let g := magneticG μ b m
    let ref := spinor (ground m z) (small m z) spinUp
    finiteShift μ m ∈ Icc 9.9e-11 1.032e-10 ∧ g - diracG z ∈ Icc 3.95e-10 4.128e-10 ∧
    reducedShift z g (a.E / m) ∈ Ioc (-1.17e-13) (-3.67e-14) ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor a.P a.Q spinUp) s - chance ref s| < 6.46e-7 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have hu : μ.real univ < 1 := by rw [z, div_lt_iff₀ hd]; linarith
  have f := orbital_spec μ hm hz hu
  exact carbon_prediction μ lo hi z hm f.above hb f.cartesian f.regular f.pos i j a₀ a₁ c

/-- A witness with the nominal rms radius, for every mass and coupling
in the carbon test. The shell is used only for non-vacuity. -/
theorem carbon_inputs (lo : 137.035999156 ≤ d) (hm : 0 < m) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = 6 / d ∧
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ ∧
    μ.real univ * (2.46 / 386.17 / m) ^ 2 ≤ (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (2.48 / 386.15 / m) ^ 2 ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (2.68 / 386.15 / m) ^ 3 := by
  let R := ((2.4703 / 386.15926744) / m : ℝ).toNNReal
  have nd : 0 < d := by linarith
  have hz : 0 < 6 / d := by positivity
  have eq : (R : ℝ) = (2.4703 / 386.15926744) / m := Real.coe_toNNReal _ (by positivity)
  refine ⟨singleShell (6 / d) R, inferInstance, single_total hz.le _,
    single_int _ _ _, single_int _ _ _, ?_, ?_, ?_⟩
  all_goals
    rw [single_eval hz.le, single_total hz.le, eq]
    gcongr <;> norm_num

/-- Silicon. No eigenfunction, energy, g value or nuclear shape supplied.
The third moment cap is a separate physical input. -/
theorem silicon_static (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) (z : μ.real univ = 14 / d)
    (hm : 0 < m) (hb : b ≠ 0)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a₀ : μ.real univ * (3.11 / 386.17 / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (a₁ : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3.13 / 386.15 / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (3.32 / 386.15 / m) ^ 3) :
    let z := μ.real univ
    let a := orbital μ m
    let g := magneticG μ b m
    let ref := spinor (ground m z) (small m z) spinUp
    finiteShift μ m ∈ Icc 4.65e-9 5.29e-9 ∧ g - diracG z ∈ Icc 1.85e-8 2.116e-8 ∧
    reducedShift z g (a.E / m) ∈ Ioc (-1.95e-11) (-5.05e-12) ∧
    ∀ s : Set Position, MeasurableSet s →
      |chance (spinor a.P a.Q spinUp) s - chance ref s| < 6.07e-6 := by
  have hd : 0 < d := by linarith
  have hz : 0 < μ.real univ := by rw [z]; positivity
  have hu : μ.real univ < 1 := by rw [z, div_lt_iff₀ hd]; linarith
  have f := orbital_spec μ hm hz hu
  exact silicon_prediction μ lo hi z hm f.above hb f.cartesian f.regular f.pos i j a₀ a₁ c

/-- A witness with the nominal rms radius, for every mass and coupling
in the silicon test. The shell is used only for non-vacuity. -/
theorem silicon_inputs (lo : 137.035999156 ≤ d) (hm : 0 < m) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = 14 / d ∧
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ ∧
    μ.real univ * (3.11 / 386.17 / m) ^ 2 ≤ (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3.13 / 386.15 / m) ^ 2 ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (3.32 / 386.15 / m) ^ 3 := by
  let R := ((3.1223 / 386.15926744) / m : ℝ).toNNReal
  have nd : 0 < d := by linarith
  have hz : 0 < 14 / d := by positivity
  have eq : (R : ℝ) = (3.1223 / 386.15926744) / m := Real.coe_toNNReal _ (by positivity)
  refine ⟨singleShell (14 / d) R, inferInstance, single_total hz.le _,
    single_int _ _ _, single_int _ _ _, ?_, ?_, ?_⟩
  all_goals
    rw [single_eval hz.le, single_total hz.le, eq]
    gcongr <;> norm_num

end Zitter.BoundElectron
