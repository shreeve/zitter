/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSteepness

/-!
# Order by the second integrated potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z r : ℝ} {V : ℝ → ℝ} {a : Orbital}

def secondFlux (μ : Measure ℝ≥0) (m : ℝ) (a : Orbital) (r : ℝ) :=
  volumeExcess μ r * spatialPair a a r + secondArea μ r * steepness m a r

theorem Fits.secondFlux_step (f : Fits m z V a) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] (hr : 0 < r) :
    HasDerivAt (secondFlux μ m a)
      ((shells μ r - point (μ.real univ) r) * density a.P a.Q r +
        secondArea μ r * deriv (steepness m a) r) r := by
  refine (((volume_derivative μ hr).mul (f.spatial_step hr)).add
    ((secondArea_deriv μ hr).mul (f.steepness_step hr).2.1)).congr_deriv ?_
  unfold spatialPair mixed density
  field_simp
  ring

theorem Fits.secondFlux_end (f : Fits m z V a) (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {l : Filter ℝ} (p : ∀ᶠ r in l, 0 < r)
    (d : Tendsto (density a.P a.Q) l (𝓝 0))
    (t : Tendsto (fun r => r * density a.P a.Q r) l (𝓝 0)) :
    Tendsto (secondFlux μ m a) l (𝓝 0) := by
  have i : Tendsto (fun r => a.Q r ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
      (Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    exact Eventually.of_forall (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  have j : Tendsto (fun r => r * a.P r * a.Q r) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · filter_upwards [p] with r hr using (mul_pos (mul_pos hr (f.pos _ hr)) (f.small_pos hr)).le
    filter_upwards [p] with r hr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr.le
    unfold density
    nlinarith [sq_nonneg (a.P r - a.Q r)]
  have q : Tendsto (fun r => r ^ 4 * steepness m a r) l (𝓝 0) := by
    have v := (i.add (j.const_mul m)).const_mul 4
    rw [mul_zero, add_zero, mul_zero] at v
    apply v.congr'
    filter_upwards [p] with r hr
    unfold steepness
    field_simp
  have y := (d.const_mul (μ.real univ / 2)).add (q.const_mul (μ.real univ / 6))
  rw [mul_zero, mul_zero, add_zero] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y ?_ ?_
  · filter_upwards [p] with r hr
    exact add_nonneg (mul_nonneg (volume_range μ hr).1
      (show 0 ≤ spatialPair a a r from div_nonneg (f.pair_pos f hr).le (sq_nonneg _)))
      (mul_nonneg (secondArea_range μ hr).1 (f.steepness_step hr).1.le)
  filter_upwards [p] with r hr
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (volume_range μ hr).2
      (show 0 ≤ spatialPair a a r from div_nonneg (f.pair_pos f hr).le (sq_nonneg _))).trans_eq
    unfold spatialPair mixed density
    field_simp
  exact (mul_le_mul_of_nonneg_right (secondArea_range μ hr).2
    (f.steepness_step hr).1.le).trans_eq (mul_assoc _ _ _)

theorem Fits.secondFlux_limits (f : Fits m z V a) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (secondFlux μ m a) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (secondFlux μ m a) atTop (𝓝 0) := by
  have i := f.regular.density_limits
  have x := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  exact ⟨f.secondFlux_end μ (l := 𝓝[>] 0) self_mem_nhdsWithin i.1
    (by simpa using x.mul i.1), f.secondFlux_end μ (eventually_gt_atTop _) i.2 f.localized.tail⟩

end Zitter.BoundElectron
