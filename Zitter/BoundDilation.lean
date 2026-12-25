/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPower

/-!
# Changing nuclear size at fixed shape and charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m s r : ℝ}

/-- Move every shell to s times its radius. Use on positive factors. -/
def dilate (μ : Measure ℝ≥0) (s : ℝ) : Measure ℝ≥0 :=
  μ.map (fun R => s.toNNReal * R)

instance dilate_finite (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s : ℝ) :
    IsFiniteMeasure (dilate μ s) := by unfold dilate; infer_instance

theorem dilate_total (μ : Measure ℝ≥0) (s : ℝ) :
    (dilate μ s).real univ = μ.real univ := by
  rw [Measure.real, Measure.real, dilate, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ]

theorem potential_dilate (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hs : 0 < s) (hr : 0 < r) :
    shells (dilate μ s) r = shells μ (r / s) / s := by
  have i := shell_int (dilate μ s) hr
  rw [shells, shells, dilate,
    integral_map (by fun_prop) i.aestronglyMeasurable, neg_div, ← integral_div]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with R
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.le,
    show max r (s * (R : ℝ)) = s * max (r / s) R by
      rw [mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ _ hs.ne']]
  rw [mul_inv_rev, ← div_eq_mul_inv]

theorem radial_dilate {V W P Q : ℝ → ℝ} {E : ℝ} (hs : 0 < s)
    (w : ∀ r, 0 < r → W r = V (r / s) / s)
    (h : Radial (s * m) E V P Q) :
    Radial m (E / s) W (fun r => P (r / s)) (fun r => Q (r / s)) := by
  constructor
  · intro r hr
    refine ((h.upper _ (div_pos hr hs)).comp r ((hasDerivAt_id' r).div_const s)).congr_deriv ?_
    rw [w r hr]
    field_simp
  · intro r hr
    refine ((h.lower _ (div_pos hr hs)).comp r ((hasDerivAt_id' r).div_const s)).congr_deriv ?_
    rw [w r hr]
    field_simp

theorem shift_dilate (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hs : 0 < s) (hm : 0 < m) :
    finiteShift (dilate μ s) m = finiteShift μ (s * m) := by
  have f := orbital_spec μ (mul_pos hs hm) hz hu
  have g := orbital_spec (dilate μ s) hm (by rwa [dilate_total]) (by rwa [dilate_total])
  let a := orbital μ (s * m)
  have l : Tendsto (fun r => r / s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_div] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).div_const s
    · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr hs
  have u : Tendsto (fun r => r / s) atTop atTop := tendsto_id.atTop_div_const hs
  have p (r : ℝ) (hr : 0 < r) := f.pos (r / s) (div_pos hr hs)
  have d : Regular (fun r => a.P (r / s)) (fun r => a.Q (r / s)) :=
    ⟨f.regular.leftP.comp l, f.regular.leftQ.comp l, f.regular.rightP.comp u,
      f.regular.rightQ.comp u, 1, one_pos, Or.inl (p 1 one_pos).ne'⟩
  have v := radial_dilate hs (fun _ hr => potential_dilate μ hs hr) f.radial
  have b := v.least_nodeless d g.source p (div_pos f.energy hs)
    ((div_lt_iff₀ hs).mpr (by rw [mul_comm m]; exact f.bound))
  rw [finiteShift, finiteShift, dilate_total, g.least.unique b, div_div]

/-- Strict two-sided scaling under any dilation of an extended spherical nucleus.
The left equality and the right equality are both impossible at finite size. -/
theorem radius_scaling (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hc : 4 * (μ.real univ) ^ 2 < 3)
    (h : μ (Ioi 0) ≠ 0) (hs : 1 < s) :
    0 < finiteShift μ m ∧ finiteShift μ m < finiteShift (dilate μ s) m ∧
    finiteShift (dilate μ s) m < s ^ (2 * root (μ.real univ)) * finiteShift μ m := by
  rw [shift_dilate μ hz (subcritical hz hc).1 (one_pos.trans hs) hm]
  have t := two_masses μ hz hc h hm (lt_mul_of_one_lt_left hm hs)
  rwa [mul_div_cancel_right₀ _ hm.ne'] at t

end Zitter.BoundElectron
