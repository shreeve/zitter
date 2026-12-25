/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityCurrent

/-!
# One 1s electron density determines the entire spherical source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {n V : ℝ → ℝ} {m z r c B : ℝ} {a : Orbital}

/-- The local energy E - V. Recovering it uses one further derivative,
in contrast with the first-derivative magnetic reconstruction. -/
def fieldFromDensity (m : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  deriv (fun s => arctan (ratioFromDensity m n s)) r +
    m * scalarFromDensity m n r + speedFromDensity m n r / r

/-- The energy reference is fixed by decay of V at infinity. -/
def levelFromDensity (m : ℝ) (n : ℝ → ℝ) := limUnder atTop (fieldFromDensity m n)

/-- Use secants approaching from above at both ends to include any atom at A,
including a central point when A = 0. -/
def sourceFromDensity (m : ℝ) (n : ℝ → ℝ) (A : ℝ≥0) :=
  limUnder (𝓝[>] A) (fun s : ℝ≥0 =>
    let r := (A + s) / 2
    (fieldFromDensity m n r - fieldFromDensity m n s) / ((r : ℝ)⁻¹ - (s : ℝ)⁻¹))

theorem Fits.reconstruct_field (f : Fits m z V a) (hc : 0 < c)
    (e : ∀ s, 0 < s → n s = c * density a.P a.Q s) (hr : 0 < r) :
    fieldFromDensity m n r = a.E - V r := by
  have d := (hasDerivAt_arctan _).comp r (f.radial.ratio_deriv hr (f.pos _ hr))
  have i := d.congr_of_eventuallyEq
    (f₁ := fun s => arctan (ratioFromDensity m n s)) (by
      filter_upwards [lt_mem_nhds hr] with s hs using congrArg arctan (f.reconstruct_ratio hc e hs))
  have := f.pos r hr
  simp only [fieldFromDensity, i.deriv, scalarFromDensity, speedFromDensity,
    f.reconstruct_ratio hc e hr]
  field_simp
  ring

theorem Fits.reconstruct_level (f : Fits m z V a) (hc : 0 < c)
    (e : ∀ s, 0 < s → n s = c * density a.P a.Q s) : levelFromDensity m n = a.E := by
  have d := f.vanish.const_sub a.E
  rw [sub_zero] at d
  exact (d.congr' ((eventually_gt_atTop 0).mono fun _ hr =>
    (f.reconstruct_field hc e hr).symm)).limUnder_eq

theorem enclosed_continuous_right (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (A : ℝ≥0) :
    Tendsto (fun s => μ.real (Iic s)) (𝓝[>] A) (𝓝 (μ.real (Iic A))) := by
  have k : (⋂ R > A, Iic R) = Iic A := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun g => le_of_forall_gt_imp_ge_of_dense g, fun g _ t => g.trans t.le⟩
  have v := tendsto_measure_biInter_gt (μ := μ) (a := A) (s := Iic)
    (fun _ _ => nullMeasurableSet_Iic) (fun _ _ _ t => Iic_subset_Iic.mpr t)
    ⟨A + 1, by simp, measure_ne_top _ _⟩
  rw [k] at v
  exact (ENNReal.tendsto_toReal (measure_ne_top μ (Iic A))).comp v

/-- Inversion for all finite spherical measures, with no radius, moment,
smoothness, normalization or total strength supplied to the inverse. -/
theorem reconstruct_source (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hc : 0 < c) (e : ∀ r, 0 < r → n r = c * density (orbital μ m).P (orbital μ m).Q r)
    (A : ℝ≥0) : sourceFromDensity m n A = μ.real (Iic A) := by
  have f := orbital_spec μ hm hz hu
  let F := fun s : ℝ≥0 =>
    let r := (A + s) / 2
    (fieldFromDensity m n r - fieldFromDensity m n s) / ((r : ℝ)⁻¹ - (s : ℝ)⁻¹)
  have i : ∀ᶠ s in 𝓝[>] A, μ.real (Iic A) ≤ F s ∧ F s ≤ μ.real (Iic s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    let r := (A + s) / 2
    have v : (A : ℝ) < s := hs
    have j : (A : ℝ) < r := by unfold r; push_cast; linarith
    have k : (r : ℝ) < s := by unfold r; push_cast; linarith
    have hr := (NNReal.coe_nonneg A).trans_lt j
    have p := charge_secant μ hr (show r < s from k)
    have y := sub_pos.mpr (inv_strictAnti₀ hr k)
    have d : F s = (shells μ s - shells μ r) / ((r : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
      change (fieldFromDensity m n r - fieldFromDensity m n s) / _ = _
      rw [f.reconstruct_field hc e hr, f.reconstruct_field hc e (hr.trans k)]
      ring
    rw [d]
    exact ⟨(measureReal_mono (μ := μ) (Iic_subset_Iic.mpr (show A ≤ r from j.le))).trans
      ((le_div_iff₀ y).mpr p.1), (div_le_iff₀ y).mpr p.2⟩
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (enclosed_continuous_right μ A) (i.mono fun _ h => h.1) (i.mono fun _ h => h.2)).limUnder_eq

end Zitter.BoundElectron
