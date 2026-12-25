/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFilledPotential

/-!
# A sharp static upper bound from the mean density inside each radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Mean volume density inside a ball is nonincreasing with its radius.
This is weaker than requiring a monotone local density. Central atoms
are permitted. At radius zero the cross product adds no constraint. -/
def Central (μ : Measure ℝ≥0) : Prop :=
  ∀ R S : ℝ≥0, R ≤ S → μ.real (Iic S) * (R : ℝ) ^ 3 ≤ μ.real (Iic R) * (S : ℝ) ^ 3

variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {z m A B : ℝ}

theorem central_filled (hz : 0 ≤ z) (hA : 0 < A) : Central (filled z A) := by
  intro R S h
  have j : (R : ℝ) ≤ S := h
  rw [filled_enclosed hz hA, filled_enclosed hz hA, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
  have v : min A (S : ℝ) * R ≤ min A (R : ℝ) * S := by
    rcases le_total A (R : ℝ) with l|l
    · rw [min_eq_left l, min_eq_left (l.trans j)]
      gcongr
    rw [min_eq_right l, mul_comm (R : ℝ)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (NNReal.coe_nonneg R)
  gcongr

theorem Central.crosses (h : Central μ) (hA : 0 < A) :
    Crosses μ (filled (μ.real univ) A) := by
  intro R S t l
  have p : 0 ≤ μ.real univ := measureReal_nonneg
  have k := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr l
  change μ.real (Iic R) < (filled (μ.real univ) A).real (Iic R) at k
  rw [filled_enclosed p hA] at k
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (Iic S) ≤ (filled (μ.real univ) A).real (Iic S)
  rw [filled_enclosed p hA]
  rcases le_total A (S : ℝ) with a|a
  · rw [min_eq_left a, mul_div_cancel_right₀ _ (pow_ne_zero 3 hA.ne')]
    exact measureReal_mono (subset_univ _)
  rw [min_eq_right a]
  rw [min_eq_right (le_trans (show (R : ℝ) ≤ S from t) a)] at k
  have r := NNReal.coe_nonneg R
  have j : 0 < (R : ℝ) := by
    refine r.lt_of_ne ?_
    intro e
    rw [← e, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div] at k
    exact measureReal_nonneg.not_gt k
  apply le_of_mul_le_mul_right _ (pow_pos j 3)
  refine (h R S t).trans ((mul_le_mul_of_nonneg_right k.le (by positivity :
    0 ≤ (S : ℝ) ^ 3)).trans_eq ?_)
  ring

/-- Under the mean-density condition, the uniform ball of the stated
rms radius uniquely maximizes both readings. A is its outer radius. -/
theorem filled_ceiling (h : Central μ) (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hA : 0 < A)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (j : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3 / 5 * A ^ 2)) :
    let ν := filled (μ.real univ) A
    (orbital μ m).E ≤ (orbital ν m).E ∧ ((orbital μ m).E = (orbital ν m).E ↔ μ = ν) ∧
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) :=
  (h.crosses hA).readings hm hB hz hu (filled_total hz.le hA) i (filled_second hz.le hA).1
    (j.trans_eq (filled_second hz.le hA).2.symm)

theorem not_central_shell (hz : 0 < z) {R : ℝ≥0} (hr : 0 < (R : ℝ)) :
    ¬ Central (singleShell z R) := by
  let S : ℝ≥0 := R / 2
  have q : 0 < R := hr
  have t : S < R := half_lt_self q
  have u : 0 < (S : ℝ) := show 0 < S from half_pos q
  intro h
  have i := h S R t.le
  have v : R ∉ Iic S := not_le.mpr t
  apply (mul_pos hz (pow_pos u 3)).not_ge
  simpa [singleShell, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, v,
    ENNReal.toReal_ofReal hz.le] using i

end Zitter.BoundElectron
