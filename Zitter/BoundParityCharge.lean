/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityForms

/-!
# Right electric fields count the charge on the sphere
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

def inside (μ : Measure ℝ≥0) (r : ℝ) := μ.real (Iic r.toNNReal)

theorem toNN_lt (hr : 0 < r) (hs : r < s) : r.toNNReal < s.toNNReal := by
  change (r.toNNReal : ℝ) < (s.toNNReal : ℝ)
  rwa [Real.coe_toNNReal _ hr.le,Real.coe_toNNReal _ (hr.trans hs).le]

theorem inside_right (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    Tendsto (inside μ) (𝓝[>] r) (𝓝 (inside μ r)) := by
  have t : Tendsto Real.toNNReal (𝓝[>] r) (𝓝[>] r.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(by fun_prop : Continuous Real.toNNReal).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact toNN_lt hr hs
  exact (enclosed_continuous_right μ _).comp t

theorem inside_mono (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Monotone (inside μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_mono h))

theorem inside_le (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (r : ℝ) :
    inside μ r ≤ μ.real univ := measureReal_mono (subset_univ _)

/-- Gauss' law at every positive radius, including a shell at r. -/
theorem gauss (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    HasDerivWithinAt (shells μ) (inside μ r / r ^ 2) (Ici r) r := by
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl r)]
  have c : Tendsto (fun s : ℝ => r * s) (𝓝[>] r) (𝓝 (r ^ 2)) := by
    rw [sq]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul r
  have t (s : ℝ) (hs : r < s) : inside μ r / (r * s) ≤ slope (shells μ) r s ∧
      slope (shells μ) r s ≤ inside μ s / (r * s) := by
    have a := hr.trans hs
    have j : 0 < (r.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ hr.le]
    have i := charge_secant μ j (toNN_lt hr hs : r.toNNReal < s.toNNReal)
    dsimp only at i
    rw [Real.coe_toNNReal _ hr.le,Real.coe_toNNReal _ a.le] at i
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hs),div_le_iff₀ (sub_pos.mpr hs)]
    have u (x : ℝ) : x / (r * s) * (s - r) = x * (r⁻¹ - s⁻¹) := by field_simp
    rw [u,u]
    exact i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.div c (by positivity)) ((inside_right μ hr).div c (by positivity))
    (by filter_upwards [self_mem_nhdsWithin] with s hs using (t s hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs using (t s hs).2)

end Zitter.BoundElectron.Parity
