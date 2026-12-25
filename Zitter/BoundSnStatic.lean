/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnScale

/-!
# Shape-independent static magnetic ceilings for tin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {B d c A C : ℝ}

theorem sn_window (hd : d ∈ Icc 137.035999 137.036001) :
    50 / d ∈ Icc (0.3648676 : ℝ) 0.3648677 := by
  have nd : 0 < d := by linarith only [hd.1]
  rw [mem_Icc, le_div_iff₀ nd, div_le_iff₀ nd]
  exact ⟨by linarith only [hd.2], by linarith only [hd.1]⟩

theorem sn_static (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (p : snR < A) (q : A ≤ 0.01204)
    (k : 3.8071 * (A / snR * (1 + 0.86212 * (A / snR - 1)) * 0.0000038125) ≤ C)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * A ^ 2) :
    magneticG μ B 1 - diracG (μ.real univ) < C := by
  have w := sn_window hd
  rw [← hz] at w
  have h : 0 < μ.real univ := by linarith only [w.1]
  have u : μ.real univ < 1 := by linarith only [w.2]
  have a := snR_pos.trans p
  have g := sharp_magnetic_ceiling μ one_pos hB h u (A := A.toNNReal)
    (by rwa [Real.coe_toNNReal _ a.le]) i (by rwa [Real.coe_toNNReal _ a.le])
  exact (sub_le_sub_right g.1 _).trans_lt ((sn_envelope w hB p q).trans_le k)

/-- Three tests for the static 1s Dirac shift. In units m = 1, c here
is the reduced electron Compton wavelength in fm. The only nuclear
inputs are total positive charge, spherical symmetry and an rms cap. -/
theorem sn_static_limits (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c) :
    let M := ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ
    let z := μ.real univ
    let g := magneticG μ B 1 - diracG z
    (M ≤ z * (4.6342 / c) ^ 2 → g < 0.000014515) ∧
    (M ≤ z * (4.638 / c) ^ 2 → g < 0.000014537) ∧
    (M ≤ z * (4.644 / c) ^ 2 → g < 0.000014572) := by
  have u := sn_window hd
  have t : 0 < μ.real univ := by rw [hz]; linarith only [u.1]
  refine ⟨fun j => sn_static μ hB hd hz i (A := 4.63421 / 386.15) ?_ ?_ ?_ ?_,
    fun j => sn_static μ hB hd hz i (A := 4.638 / 386.15) ?_ ?_ ?_ ?_,
    fun j => sn_static μ hB hd hz i (A := 4.644 / 386.15) ?_ ?_ ?_ ?_⟩
  all_goals try (norm_num [snR]; done)
  all_goals
    apply j.trans
    gcongr
  norm_num

end Zitter.BoundElectron
