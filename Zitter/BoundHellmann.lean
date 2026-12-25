/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMassTail

/-!
# Hellmann--Feynman without a differentiability postulate
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B : ℝ}

theorem continuous_secant (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ContinuousAt (fun n => secant (orbital μ m) (orbital μ n)) m := by
  have f := orbital_spec μ hm hz hu
  obtain ⟨C, i, w⟩ := mass_domination μ hm hz hu
  let a := orbital μ m
  have u : ContinuousAt (fun n => ∫ r in Ioi (0 : ℝ), mixed a (orbital μ n) r) m := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun n => mixed a (orbital μ n)) (f := mixed a a) C ?_ ?_ i ?_
    · filter_upwards [lt_mem_nhds hm] with n hn using
        (f.mixed_int (orbital_spec μ hn hz hu)).1.aestronglyMeasurable
    · filter_upwards [w] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (hn _ hr).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have j := (orbital_continuity μ hm hz hu (mem_Ioi.mp hr)).2
      exact (j.1.tendsto.const_mul (a.P r)).add (j.2.tendsto.const_mul (a.Q r))
  have v : ContinuousAt (fun n => ∫ r in Ioi (0 : ℝ), scalar a (orbital μ n) r) m := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun n => scalar a (orbital μ n)) (f := scalar a a) C ?_ ?_ i ?_
    · filter_upwards [lt_mem_nhds hm] with n hn using
        (f.mixed_int (orbital_spec μ hn hz hu)).2.aestronglyMeasurable
    · filter_upwards [w] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using (hn _ hr).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have j := (orbital_continuity μ hm hz hu (mem_Ioi.mp hr)).2
      exact (j.1.tendsto.const_mul (a.P r)).sub (j.2.tendsto.const_mul (a.Q r))
  exact v.div u (f.mixed_pos f).ne'

/-- The mass derivative at fixed charge measure equals the expectation of beta.
All boundary terms and the limit of the cross integrals are proved above. -/
theorem mass_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    HasDerivAt (fun n => (orbital μ n).E)
      (betaMean (orbital μ m).P (orbital μ m).Q) m := by
  have f := orbital_spec μ hm hz hu
  rw [hasDerivAt_iff_tendsto_slope, ← secant_self]
  apply ((continuous_secant μ hm hz hu).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with n h hn
  have d := (f.mass_secant (orbital_spec μ hn hz hu)).1
  rw [slope_def_field, d, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (show n ≠ m from h))]

def magneticG (μ : Measure ℝ≥0) (B m : ℝ) :=
  readout m B (shells μ) (orbital μ m).P (orbital μ m).Q

/-- The standard relation for the static 1s g factor, from the full Cartesian
matrix elements and the mass derivative of the least regular level. -/
theorem magnetic_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    magneticG μ B m = 2 / 3 * (1 + 2 * deriv (fun n => (orbital μ n).E) m) := by
  have f := orbital_spec μ hm hz hu
  rw [magneticG, f.radial.readout_eq f.regular f.localized hm hB,
    f.radial.magnetic_identity f.regular f.localized, (mass_derivative μ hm hz hu).deriv]

end Zitter.BoundElectron
