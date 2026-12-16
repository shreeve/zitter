/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpreadBound
import Zitter.SexticCoefficients

/-!
# Attaining the relaxed integer bound

The comparison uses the observed mass ratios in electron units. The
coefficients were chosen using these ratios. The result concerns the
remaining angular degree of freedom, not a minimum in the scale or
spread directions.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Set

private def testSlope (v w : ℝ) : ℝ :=
  -5 * (1 + v + w) ^ 3 - 203 * (6 * (v + v * w + w) - (1 + v + w) ^ 2) *
    (1 + v + w) + 202 * 12 * (v * w)

private theorem testSlope_cont (v : ℝ) : Continuous (testSlope v) := by
  unfold testSlope
  fun_prop

private theorem slope_hit {v w : ℝ} (hv : 1 < v) (hw : v < w) (eq : testSlope v w = 0) :
    StrictShapeMin (familySextic (-3) (-14) (-13) 11 14 (-14) 13) 1 v w := by
  have hs : 0 < 1 + v + w := by linarith
  apply (family_vertex_general hv hw _ _ _ _ _ _ _).mpr
  refine ⟨by norm_num, ?_⟩
  norm_num
  field_simp
  unfold testSlope at eq
  linarith only [eq]

/-- A sextic of height fourteen gives strict local selection for a
spectrum in the measured window. The same coefficients cannot fit
the exact Koide circle there. -/
theorem relaxed_coefficient_attained :
    ∃ v w : ℝ, 1 < v ∧ 206.7682781 ≤ v ^ 2 ∧ v ^ 2 ≤ 206.7682873 ∧
      58.96922 < w ∧ w < 58.96923 ∧
      StrictShapeMin (familySextic (-3) (-14) (-13) 11 14 (-14) 13) 1 v w ∧
      3 * (1 + v ^ 2 + w ^ 2) ≠ 2 * (1 + v + w) ^ 2 := by
  let v : ℝ := 14.379439582
  let J := testSlope v
  have l : J 58.969221 ≤ 0 := by norm_num [J, testSlope, v]
  have r : 0 ≤ J 58.969229 := by norm_num [J, testSlope, v]
  obtain ⟨w, ⟨a, b⟩, eq⟩ := intermediate_value_Icc
    (show (58.969221 : ℝ) ≤ 58.969229 by norm_num)
    (show ContinuousOn J (Icc 58.969221 58.969229) from
      (testSlope_cont v).continuousOn)
    (show (0 : ℝ) ∈ Icc (J 58.969221) (J 58.969229) from ⟨l, r⟩)
  have hv : 1 < v := by norm_num [v]
  have hw : v < w := by unfold v; linarith
  have hl : 206.76825 ≤ v ^ 2 := by norm_num [v]
  have hu : v ^ 2 ≤ 206.76831 := by norm_num [v]
  have hm := slope_hit hv hw eq
  refine ⟨v, w, hv, by norm_num [v], by norm_num [v], by linarith,
    by linarith, hm, ?_⟩
  intro hk
  have h := sextic_coefficient_bound hv hw hk hl hu hm (M := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h

end Zitter.Spectroscopy
