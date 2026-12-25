/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConcentration

/-!
# Dilation, mass and the logarithmic derivative measured by the reduced g factor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m s B : ℝ}

theorem energy_dilate (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hs : 0 < s) :
    (orbital (dilate μ s) m).E = (orbital μ (s * m)).E / s := by
  have t := shift_dilate μ hz hu hs hm
  rw [finiteShift, finiteShift, dilate_total, sub_left_inj, ← div_div,
    div_left_inj₀ hm.ne'] at t
  exact t

theorem magnetic_dilate (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hs : 0 < s) (hB : B ≠ 0) :
    magneticG (dilate μ s) B m = magneticG μ B (s * m) := by
  have w := (mass_derivative μ (mul_pos hs hm) hz hu).comp m
    ((hasDerivAt_id' m).const_mul s)
  have t := (w.div_const s).congr_of_eventuallyEq
    (f₁ := fun n => (orbital (dilate μ s) n).E)
    (by filter_upwards [lt_mem_nhds hm] with n hn using energy_dilate μ hn hz hu hs)
  rw [magnetic_derivative _ hm (by rwa [dilate_total]) (by rwa [dilate_total]) hB,
    magnetic_derivative μ (mul_pos hs hm) hz hu hB, t.deriv,
    (mass_derivative μ (mul_pos hs hm) hz hu).deriv]
  rw [mul_one, mul_div_cancel_right₀ _ hs.ne']

/-- The logarithmic size derivative of the power-normalized energy shift
at the actual size. This applies even for a measure with a central atom. -/
theorem radius_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    let z := μ.real univ
    HasDerivAt (fun s => finiteShift (dilate μ s) m / s ^ (2 * root z))
      (3 / 4 * reducedShift z (magneticG μ B m) ((orbital μ m).E / m)) 1 := by
  let p := 2 * root (μ.real univ)
  have w := (finite_derivative μ hz hu (show 0 < 1 * m by positivity) hB).comp (1 : ℝ)
    ((hasDerivAt_id' (1 : ℝ)).mul_const m)
  have j := (w.fun_div (Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero))
    (rpow_pos_of_pos one_pos _).ne').congr_of_eventuallyEq
    (f₁ := fun s => finiteShift (dilate μ s) m / s ^ p) (by
      filter_upwards [lt_mem_nhds one_pos] with s hs
      exact congrArg (· / s ^ p) (shift_dilate μ hz hu hs hm))
  refine j.congr_deriv ?_
  simp only [Function.comp_apply, one_mul, Real.one_rpow, mul_one, one_pow, div_one]
  unfold p finiteShift reducedShift inferred diracG
  field_simp
  ring

/-- The fractional energy is strictly increasing with mass for every
extended positive source, without the dipole integrability restriction. -/
theorem fractional_increase (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (h : μ (Ioi 0) ≠ 0) :
    StrictMonoOn (finiteShift μ) (Ioi 0) := by
  have d := fun r hr => finite_derivative μ hz hu (m := r) hr one_ne_zero
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hr => (d _ hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  have p : 0 < r := interior_subset hr
  have f := orbital_spec μ p hz hu
  have u := energy_magnetism_size f.cartesian f.regular f.localized f.source f.pos
    f.energy f.bound one_ne_zero
  have k := (shell_rigidity μ).not.mpr h
  have i := u.1.lt_of_ne (u.2.2.1.not.mpr (fun e => k ⟨_, e⟩))
  rw [(d r p).deriv]
  apply div_pos _ p
  unfold inferred magneticG
  linarith only [i]

end Zitter.BoundElectron
