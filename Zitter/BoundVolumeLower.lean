/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTwoMass

/-!
# Lower energy bounds from the density on one sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

theorem volume_origin (μ : Measure ℝ≥0) : volumeExcess μ 0 = 0 := by
  have h : shellArea 0 = fun _ => 0 := by
    ext R
    simp only [shellArea, positiveSq, sub_zero, max_eq_left (NNReal.coe_nonneg R), mul_zero,
      add_zero]
    rcases (NNReal.coe_nonneg R).eq_or_lt with e|e
    · rw [← e]
      norm_num
    field_simp
    ring
  simp [volumeExcess, h]

theorem volume_continuous (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    ContinuousOn (volumeExcess μ) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with rfl|h
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, volume_origin]
    exact volume_excess_zero μ
  exact (volume_derivative μ h).continuousAt.continuousWithinAt

/-- The energy cost of weakening an attractive potential controls its volume
integral on every ball, with coefficient given by the outer density. -/
theorem Fits.volume_lower (f : Fits m z (shells μ) a) (g : Fits m z (shells ν) b)
    (u : μ.real univ = ν.real univ) (h : ∀ r, 0 < r → shells ν r ≤ shells μ r)
    (p : 0 < H) :
    radialLaw a.P a.Q H / H ^ 2 * (volumeExcess μ H - volumeExcess ν H) ≤ a.E - b.E := by
  let C := radialLaw a.P a.Q H / H ^ 2
  let F := fun r => C * (volumeExcess μ r - volumeExcess ν r)
  let W := fun r => (shells μ r - shells ν r) * radialLaw a.P a.Q r
  have i : IntegrableOn W (Ioi 0) := by
    simp only [W, radialLaw, ← mul_div_assoc, sub_mul]
    exact ((f.trial.potential_int f).sub (f.trial.potential_int g)).integrable.div_const _
  have k : (∫ r in Ioi (0 : ℝ), W r) ≤ a.E - b.E := by
    have t := f.perturbation g
    simp only [show ∀ r, (shells ν r - shells μ r) * radialLaw a.P a.Q r = -W r by
      intro r; unfold W; ring, integral_neg] at t
    linarith only [t]
  have j (r : ℝ) (hr : 0 < r) := ((volume_derivative μ hr).sub
    (volume_derivative ν hr)).const_mul C
  have d : F H - F 0 ≤ ∫ x in (0 : ℝ)..H, W x := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le p.le
      (continuousOn_const.mul (((volume_continuous μ).sub (volume_continuous ν)).mono
        Icc_subset_Ici_self)) (fun x hx => (j x hx.1).hasDerivWithinAt)
    · rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact i.mono_set Ioc_subset_Ioi_self
    intro r hr
    have w := f.radial.weight_pos f.regular f.localized
    have l := hr.1
    have e : C * r ^ 2 ≤ radialLaw a.P a.Q r := by
      have v := (f.spatial_decreasing f).antitoneOn l p hr.2.le
      simp only [C, radialLaw, density, spatialPair, mixed, ← sq] at v ⊢
      field_simp at v ⊢
      linarith only [v]
    dsimp only [W]
    rw [u]
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (h r l))]
  simp only [intervalIntegral.integral_of_le p.le, F, volume_origin, sub_zero, mul_zero] at d
  refine d.trans ((setIntegral_mono_set i ?_
    (Eventually.of_forall fun r (hr : r ∈ Ioc 0 H) => hr.1)).trans k)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (sub_nonneg.mpr (h r hr)) (f.law.2.2 _ hr).le

end Zitter.BoundElectron
