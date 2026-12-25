/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConcentration

/-!
# A single change of order of enclosed charges
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- The first distribution may be more concentrated near zero and
more diffuse far out. Once its enclosed charge falls below the second,
it must remain no greater. There is no density requirement. -/
def Crosses (μ ν : Measure ℝ≥0) : Prop :=
  ∀ A C : ℝ≥0, A ≤ C → μ (Iic A) < ν (Iic A) → μ (Iic C) ≤ ν (Iic C)

variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {m B r s d : ℝ}

theorem Crosses.potential (o : Crosses μ ν) (p : 0 < r) (i : r ≤ s) (hd : d ≤ 0)
    (j : d + shells ν r - shells μ r < 0) :
    d + shells ν s - shells μ s ≤ 0 := by
  by_cases h : ∀ A : ℝ≥0, r ≤ (A : ℝ) → (A : ℝ) < s → ν (Iic A) ≤ μ (Iic A)
  · linarith only [enclosed_interval ν μ p i h, j]
  push Not at h
  obtain ⟨A, _, t, y⟩ := h
  have v : 0 ≤ shells μ s - shells ν s := by
    have x := (shells_vanish ν).sub (shells_vanish μ)
    rw [sub_zero] at x
    apply le_of_neg_le_neg
    rw [neg_zero, neg_sub]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds x
    filter_upwards [eventually_ge_atTop s] with u hu
    exact enclosed_interval μ ν (p.trans_le i) hu (fun C l _ => o A C (t.le.trans l) y)
  linarith only [v, hd]

/-- For this crossing order, an energy comparison implies the same
magnetic comparison. The sources need not have the same total charge. -/
theorem Crosses.magnetic (o : Crosses μ ν) (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1)
    (e : (orbital μ m).E ≤ (orbital ν m).E) :
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) :=
  spherical_magnetic_compare μ ν hm hB hz hu hz' hu'
    (fun _ _ p i => o.potential p i (sub_nonpos.mpr e))

theorem volume_excess_limit (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ) :
    Tendsto (volumeExcess μ) atTop (𝓝 ((∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) / 6)) := by
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence (F := shellArea)
    (fun S : ℝ≥0 => (S : ℝ) ^ 2) (Eventually.of_forall fun x =>
      (area_measurable x).aestronglyMeasurable) ?_ i ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards with S
    rw [Real.norm_of_nonneg (area_range hr S).1]
    exact area_le_sq hr S
  filter_upwards with R
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (R : ℝ)] with r hr using (area_outside hr).symm

theorem volume_excess_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (volumeExcess μ) (𝓝[>] 0) (𝓝 0) := by
  have k := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (a := 0))).pow 2
  have j := k.const_mul (μ.real univ / 2)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using (volume_range μ hr).1
  filter_upwards [self_mem_nhdsWithin] with r hr using (volume_range μ hr).2

end Zitter.BoundElectron
