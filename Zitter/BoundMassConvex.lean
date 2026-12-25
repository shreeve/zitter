/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticDilation

/-!
# Convexity of the static 1s energy in the lepton mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n B : ℝ}

/-- Static mass comparison. The point nucleus is the sole case where a
change of positive mass leaves the bound g factor unchanged. -/
theorem magnetic_mass (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (i : m < n)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    magneticG μ B m ≤ magneticG μ B n ∧
    (magneticG μ B m = magneticG μ B n ↔ μ (Ioi 0) = 0) := by
  let s := n / m
  have hn := hm.trans i
  have h : 0 < s := div_pos hn hm
  have a : 1 < s := (one_lt_div hm).mpr i
  have e : s * m = n := div_mul_cancel₀ _ hm.ne'
  have k (A : ℝ≥0) : dilate μ s (Iic A) ≤ μ (Iic A) := by
    rw [dilate, Measure.map_apply (by fun_prop) measurableSet_Iic]
    apply measure_mono
    intro R r
    have v : (1 : ℝ≥0) ≤ s.toNNReal := by
      change (1 : ℝ) ≤ (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ h.le]
      exact a.le
    exact le_trans (le_mul_of_one_le_left (by positivity) v) (show s.toNNReal * R ≤ A from r)
  have u := enclosed_magnetic μ (dilate μ s) hm hB hz hu (by rwa [dilate_total])
    (by rwa [dilate_total]) k
  rw [magnetic_dilate μ hm hz hu h hB, e] at u
  refine ⟨u.1, fun y => ?_, fun z => ?_⟩
  · by_contra j
    have l := shift_dilate μ hz hu h hm
    rw [← u.2.mp y, e] at l
    exact (fractional_increase μ hz hu j hm hn i).ne l
  have v (x : ℝ) (hx : 0 < x) : diracG (μ.real univ) = magneticG μ B x := by
    have f := orbital_spec μ hx hz hu
    exact (one_probe_probability μ hz hu hx f.above hB f.cartesian f.regular f.pos).2.2.2.1.mpr z
  exact (v m hm).symm.trans (v n hn)

theorem mass_convex (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ConvexOn ℝ (Ioi 0) (fun m => (orbital μ m).E) := by
  have d := fun r hr => mass_derivative μ (m := r) hr hz hu
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _)
    (fun _ h => (d _ h).continuousAt.continuousWithinAt)
    (fun _ h => (d _ (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy i
  rcases i.eq_or_lt with rfl|j
  · exact le_rfl
  have t := (magnetic_mass μ (interior_subset hx) j hz hu one_ne_zero).1
  rw [magnetic_derivative μ (interior_subset hx) hz hu one_ne_zero,
    magnetic_derivative μ (interior_subset hy) hz hu one_ne_zero] at t
  linarith only [t]

theorem extended_mass_convex (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (h : μ (Ioi 0) ≠ 0) :
    StrictConvexOn ℝ (Ioi 0) (fun m => (orbital μ m).E) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun _ v => (mass_derivative μ v hz hu).continuousAt.continuousWithinAt) ?_
  intro x hx y hy i
  have t := magnetic_mass μ (interior_subset hx) i hz hu one_ne_zero
  have b := t.1.lt_of_ne (t.2.not.mpr h)
  rw [magnetic_derivative μ (interior_subset hx) hz hu one_ne_zero,
    magnetic_derivative μ (interior_subset hy) hz hu one_ne_zero] at b
  linarith only [b]

/-- Two static g readings bound the energy difference for two distinct
masses strictly if the charge has any weight at positive radius. -/
theorem two_mass_bracket (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (i : m < n)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) (h : μ (Ioi 0) ≠ 0) :
    ((orbital μ n).E - (orbital μ m).E) / (n - m) ∈
      Ioo (inferred (magneticG μ B m)) (inferred (magneticG μ B n)) := by
  have hn := hm.trans i
  have x := extended_mass_convex μ hz hu h
  have a := x.lt_slope_of_hasDerivAt hm hn i (mass_derivative μ hm hz hu)
  have b := x.slope_lt_of_hasDerivAt hm hn i (mass_derivative μ hn hz hu)
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec μ hn hz hu
  rw [magneticG, magneticG, f.radial.inferred_mean f.regular f.localized hm hB,
    g.radial.inferred_mean g.regular g.localized hn hB]
  rw [slope_def_field] at a b
  exact ⟨a, b⟩

end Zitter.BoundElectron
