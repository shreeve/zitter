/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreened

/-!
# A negative cloud around a point nucleus
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- A point coupling Z and an opposing spherical distribution μ.
All positive and negative sources in this file are prescribed. -/
def shield (Z : ℝ) (μ : Measure ℝ≥0) (r : ℝ) := point Z r - shells μ r

theorem cloud_core (h : μ {0} = 0) : Tendsto (effective (shells μ)) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun r => ∫ R : ℝ≥0, r / max r (R : ℝ) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : ℝ≥0, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (r : ℝ) (R : ℝ≥0) => r / max r (R : ℝ)) (f := fun _ => 0) (fun _ => 1)
      ?_ ?_ (integrable_const (μ := μ) (1 : ℝ)) ?_
    · filter_upwards with x
      exact (by fun_prop : Measurable (fun R : ℝ≥0 => x / max x (R : ℝ))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards with R
      have i := (mem_Ioi.mp hr).trans_le (le_max_left r (R : ℝ))
      rw [Real.norm_of_nonneg (div_nonneg (mem_Ioi.mp hr).le i.le)]
      exact (div_le_one i).mpr (le_max_left _ _)
    have a : ∀ᵐ t ∂μ, t ≠ 0 := by simpa [ae_iff] using h
    filter_upwards [a] with R hR
    have p := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR)
    have l : Tendsto (fun r : ℝ => r / (R : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
        (a := 0))).div_const (R : ℝ))
    refine l.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with r hr
    rw [max_eq_right (mem_Iio.mp hr).le]
  simpa only [integral_zero,← shell_charge] using t

theorem shield_effective (Z : ℝ) (μ : Measure ℝ≥0) (hr : 0 < r) :
    effective (shield Z μ) r = Z - effective (shells μ) r := by
  simp only [effective,shield,point]
  field_simp
  ring

theorem shielded (h : μ {0} = 0) (p : μ.real univ < Z) (u : Z < 1) :
    Screened Z (Z - μ.real univ) (shield Z μ) := by
  have v := spherical_source μ
  have y : AntitoneOn (effective (shield Z μ)) (Ioi 0) := by
    intro r hr s hs rs
    rw [shield_effective _ _ hr,shield_effective _ _ hs]
    exact sub_le_sub_left (v.1.charge hr hs rs) _
  refine ⟨⟨sub_pos.mpr p,u,?_,?_,?_,?_⟩,?_,y⟩
  · intro r hr
    rw [shield_effective _ _ hr]
    obtain ⟨a,b⟩ := shells_above_point μ r hr
    rw [point, div_le_iff₀ hr] at a
    unfold effective
    exact ⟨by linarith only [a], by linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le b]⟩
  · intro r hr s hs rs
    simp only [shield]
    linarith only [v.1.potential hr hs rs]
  · have a : ContinuousOn (point Z) (Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun _ i => (mem_Ioi.mp i).ne')
    exact a.sub (potential_continuous v.2)
  · intro r hr s hs rs
    have t := y hr hs rs
    have n : shield Z μ s ≤ 0 := by
      unfold shield
      rw [sub_nonpos,point]
      exact le_trans (div_le_div_of_nonneg_right (neg_le_neg p.le) (mem_Ioi.mp hs).le)
        (shells_above_point μ _ hs).1
    unfold effective at t
    apply le_of_mul_le_mul_left _ (mem_Ioi.mp hr)
    linarith only [t,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr rs) n]
  have t := (cloud_core h).const_sub Z
  rw [sub_zero] at t
  exact t.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr using
    (shield_effective _ _ (mem_Ioi.mp hr)).symm)

/-- The no-cloud control. -/
theorem shield_zero (Z : ℝ) : shield Z 0 = point Z := by
  funext r
  simp [shield,shells]

/-- The field differs from the central point at every positive radius. -/
theorem shield_strict (Z : ℝ) (hz : 0 < μ.real univ) (hr : 0 < r) :
    point Z r < shield Z μ r := by
  have a : 0 < ∫ R, (max r (R : ℝ))⁻¹ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (inv_pos.mpr
      (hr.trans_le (le_max_left _ _))).le) (shell_int μ hr)]
    have b : Function.support (fun R : ℝ≥0 => (max r (R : ℝ))⁻¹) = univ := by
      ext R
      simp [Function.mem_support,(hr.trans_le (le_max_left r (R : ℝ))).ne']
    rw [b]
    exact pos_iff_ne_zero.mpr (fun e => hz.ne' (by simp [Measure.real,e]))
  unfold shield shells
  linarith only [a]

end Zitter.BoundElectron
