/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLinearRoot

/-!
# The logarithmic power lost at a finite linear infrared boundary

At equal log interval T the hard infrared boundary in the linear
problem gives a T^(9/2) correction. The nonlinear mass denominator
instead gives T^(11/2) with one tenth of the coefficient.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {T L : ℕ → ℝ} {d : ℝ}

private theorem primitive_increment (ht : Tendsto T atTop atTop)
    (hl : Tendsto L atTop (𝓝 d)) (hd : 4.5 ≤ d)
    (hr : Tendsto (fun i => L i + T i) atTop atTop) :
    Tendsto (fun i => (linearPrimitive (L i + T i) - linearPrimitive (L i)) /
      (exp (T i) / (T i) ^ (4.5 : ℝ))) atTop (𝓝 (1 / criticalNorm ^ 2 * exp d)) := by
  have ha : Tendsto (fun i => T i / (L i + T i)) atTop (𝓝 1) := by
    have he := (hl.div_atTop hr).const_sub 1
    rw [sub_zero] at he
    refine he.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    change 1 - L i / (L i + T i) = _
    field_simp
    ring
  have hb := ha.rpow_const (p := (4.5 : ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hb
  have hh := ((primitive_limit.comp hr).mul hl.rexp).mul hb
  have hz := ((primitive_deriv hd).continuousAt.tendsto.comp hl).div_atTop
    ((tendsto_exp_div_rpow_atTop 4.5).comp ht)
  have h := hh.sub hz
  rw [mul_one, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with i hi ht0
  simp only [Function.comp_apply, Real.div_rpow ht0.le hi.le, exp_add]
  field_simp

private theorem linear_factor {l r : ℝ} (hl : 4.5 ≤ l) (hz : linearSource r l = 0)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    l * exp l / (2.25 * criticalMoment l) =
      (d - l) * dslope criticalResidual d l * (linearPrimitive r - linearPrimitive l) := by
  have hp : 0 < l := by linarith
  have hs := sub_smul_dslope criticalResidual d l
  rw [smul_eq_mul, critical_source_zero hd he, sub_zero] at hs
  rw [linear_expand r hl, ← hs] at hz
  have ha := critical_moment_pos hl
  field_simp at hz ⊢
  linarith

/-- Sharp correction at the positive finite linear boundary. Existence
at every sufficiently large T is supplied by linear_fixed_length. -/
theorem linear_leading (ht : Tendsto T atTop atTop)
    (hl : ∀ᶠ i in atTop, 4.5 ≤ L i ∧ linearSource (L i + T i) (L i) = 0)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (T i) * (d - L i) / (T i) ^ (4.5 : ℝ))
      atTop (𝓝 (criticalNorm ^ 2 / criticalMass d ^ 2)) := by
  have hr : Tendsto (fun i => L i + T i) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [hl] with i hi
    exact le_add_of_nonneg_left (by linarith [hi.1])
  have hu : Tendsto L atTop (𝓝 d) := by
    refine linear_endpoint hr ?_ hd he
    filter_upwards [hl, ht.eventually_ge_atTop 0] with i hi ht0
    exact ⟨⟨hi.1, le_add_of_nonneg_right ht0⟩, hi.2⟩
  have hp : 0 < d := by linarith
  have hm := critical_mass_pos hd
  have ha := critical_moment_pos hd
  have hc := critical_norm_pos
  have hq := critical_source_deriv hd he
  have hs := (continuousAt_dslope_same.mpr hq.differentiableAt).tendsto.comp hu
  rw [dslope_same, hq.deriv] at hs
  have hden := hs.mul (primitive_increment ht hu hd hr)
  have hnum := (hu.mul hu.rexp).div
    (((critical_moment_deriv hp).continuousAt.tendsto.comp hu).const_mul 2.25)
    (by positivity)
  have hn : criticalMass d * (1 / criticalNorm ^ 2 * exp d) ≠ 0 := by positivity
  have hv := hnum.div hden hn
  have hh : d / 2.25 * criticalMass d = criticalMoment d :=
    sub_eq_zero.mp (critical_source_zero hd he)
  rw [show d * exp d / (2.25 * criticalMoment d) /
    (criticalMass d * (1 / criticalNorm ^ 2 * exp d)) = criticalNorm ^ 2 / criticalMass d ^ 2
    by rw [← hh]; field_simp] at hv
  refine hv.congr' ?_
  filter_upwards [hl, hden.eventually_ne hn, ht.eventually_gt_atTop 0] with i hi hi0 ht0
  simp only [Function.comp_apply, Pi.div_apply] at hi0 ⊢
  rw [div_eq_iff hi0, linear_factor hi.1 hi.2 hd he]
  field_simp

/-- The nonlinear correction divided by T times the linear correction
tends to one tenth at equal T. This compares models at equal log
interval, without identifying their infrared boundary conditions. -/
theorem ScreenBranch.compare_linear {B : ℕ → ScreenBranch}
    (ht : Tendsto (fun i => (B i).T) atTop atTop)
    (hl : ∀ᶠ i in atTop, 4.5 ≤ L i ∧ linearSource (L i + (B i).T) (L i) = 0)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => (d - (B i).w (B i).T) / ((B i).T * (d - L i)))
      atTop (𝓝 (1 / 10)) := by
  have hm := critical_mass_pos hd
  have hc := critical_norm_pos
  have hu := (leading ht hd he).div (linear_leading ht hl hd he) (by positivity)
  rw [show criticalNorm ^ 2 / (10 * criticalMass d ^ 2) /
    (criticalNorm ^ 2 / criticalMass d ^ 2) = 1 / 10 by field_simp] at hu
  refine hu.congr' (Eventually.of_forall fun i => ?_)
  have hp := (B i).positive
  have hq : (B i).T ^ (5.5 : ℝ) = (B i).T ^ (4.5 : ℝ) * (B i).T := by
    rw [← Real.rpow_add_one hp.ne']
    ring_nf
  simp only [Pi.div_apply, hq]
  rw [div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

end Zitter.MassScale
