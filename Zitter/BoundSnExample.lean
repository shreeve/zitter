/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnRadius

/-!
# Non-vacuity of the tin-118 subtraction and the residual test
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {B d c expG refG g₀ η : ℝ}

/-- The test interval of experimental differences is compatible with
positive finite spherical sources, without the muonic radius cap. -/
theorem tin118_attainable (hB : B ≠ 0) (hd : d ∈ Icc 137.035999 137.036001)
    (b : g₀ ∈ Icc 0.000014489 0.0000146) (p : η ∈ Icc 0.99 1)
    (k : expG - refG ∈ Icc 0.00000005 0.00000012) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = 50 / d ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀) := by
  let z := 50 / d
  have w := sn_window hd
  have h : 0 < z := by unfold z; linarith only [w.1]
  have u : z < 1 := by unfold z; linarith only [w.2]
  have a : 0 < η := by linarith only [p.1]
  have j : 0 < (expG - refG) / η := div_pos (by linarith only [k.1]) a
  have t : (expG - refG) / η < 0.000001 :=
    (div_lt_iff₀ a).mpr (by linarith only [k.2, p.1])
  let g := diracG z + g₀ + (expG - refG) / η
  have l : diracG z < g := by unfold g; linarith only [j, b.1]
  have v : g < 2 := by
    unfold g diracG z
    linarith only [t, b.2, (tin_window w).2.1]
  obtain ⟨R, ⟨_, i⟩, _⟩ := magnetic_calibration one_pos hB h u l v
  refine ⟨singleShell z R.toNNReal, inferInstance, single_total h.le _, single_int _ _ _, ?_⟩
  rw [single_total h.le, ← shellG, i]
  unfold g
  field_simp
  ring

/-- The central muonic radius itself occurs for an admissible source.
Its other corrections can be set to the exact residual, which necessarily
exceeds the budget threshold. -/
theorem tin118_residual_example (hB : B ≠ 0) (hd : d ∈ Icc 137.035999 137.036001)
    (hc : 386.15 ≤ c) (b : 0.000014489 ≤ g₀) (p : 0 < η) (q : η ≤ 1) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = 50 / d ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = μ.real univ * (4.6291 / c) ^ 2 ∧
      ∃ ε : ℝ, 0.0000000241 < ε ∧
        1.9105620590 - 1.910561975 =
          η * (magneticG μ B 1 - diracG (μ.real univ) - g₀) + ε := by
  let z := 50 / d
  let R := (4.6291 / c : ℝ).toNNReal
  let μ := singleShell z R
  have h : 0 < z := by unfold z; linarith only [(sn_window hd).1]
  have a : 0 < c := by linarith
  have t := single_total h.le R
  have i := single_int z R (fun S : ℝ≥0 => (S : ℝ) ^ 2)
  have m : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) = μ.real univ * (4.6291 / c) ^ 2 := by
    rw [t, single_eval h.le]
    unfold R
    rw [Real.coe_toNNReal _ (by positivity)]
  refine ⟨μ, inferInstance, t, i, m, 1.9105620590 - 1.910561975 -
    η * (magneticG μ B 1 - diracG (μ.real univ) - g₀), ?_, by ring⟩
  refine tin118_budget μ hB hd t i hc ?_ (expG := 1.9105620590) (refG := 1.910561975)
    (by norm_num) (by norm_num) b p q (by ring)
  rw [m, t]
  gcongr
  norm_num

end Zitter.BoundElectron
