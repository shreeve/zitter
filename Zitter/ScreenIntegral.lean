/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RunningGap

/-!
# The split integral equation

Integrating the two derivatives recovers the angular max prescription.
One may split the integral at x = 1 even if the running law has a kink
there. No extrapolation to the pole is involved.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {x T : ℝ} {W H M J : ℝ → ℝ}

private theorem integrands (cm : ContinuousOn M (Icc 0 (exp T)))
    (hm : ∀ x ∈ Icc 0 (exp T), 0 < M x)
    (cw : ContinuousOn W (Icc 0 (exp T))) (hw : ∀ x ∈ Icc 0 (exp T), 1 ≤ W x) :
    ContinuousOn (fun y => y * M y / (y + M y ^ 2)) (Icc 0 (exp T)) ∧
    ContinuousOn (fun y => 2.25 / W y * M y / (y + M y ^ 2)) (Icc 0 (exp T)) := by
  have h (x : ℝ) (hx : x ∈ Icc 0 (exp T)) : x + M x ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos hx.1 (sq_pos_of_pos (hm _ hx))).ne'
  have cd := continuousOn_id.add (cm.pow 2)
  exact ⟨(continuousOn_id.mul cm).div cd h, ((continuousOn_const.div cw
    (fun x hx => (zero_lt_one.trans_le (hw x hx)).ne')).mul cm).div cd h⟩

/-- Eliminate the auxiliary flux from the differential formulation.
The coefficient below x is evaluated at x and the coefficient above
x under the integral. -/
theorem RunningGap.integral (g : RunningGap T W H M J) (hx : x ∈ Ioc 0 (exp T)) :
    M x = 2.25 / (W x * x) * (∫ y in (0 : ℝ)..x, y * M y / (y + M y ^ 2)) +
      ∫ y in x..exp T, 2.25 / W y * M y / (y + M y ^ 2) := by
  obtain ⟨cj, cf⟩ := integrands g.mass g.positive g.inverse g.band
  have hc : Icc 0 x ⊆ Icc 0 (exp T) := Icc_subset_Icc_right hx.2
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
    (g.flux.mono hc) (fun t ht => g.dj t ⟨ht.1, ht.2.trans_le hx.2⟩)
    ((cj.mono hc).intervalIntegrable_of_Icc hx.1.le)
  rw [g.ir, sub_zero] at hj
  let F (y : ℝ) := 2.25 / W y * M y / (y + M y ^ 2)
  have hi (a b : ℝ) (ha : 0 < a) (hb : b ≤ exp T) (hab : a ≤ b) :
      IntervalIntegrable F volume a b :=
    (cf.mono (Icc_subset_Icc ha.le hb)).intervalIntegrable_of_Icc hab
  let Y := screenSource W M J
  have eq (a b : ℝ) (ha : 0 < a) (hb : b ≤ exp T) (hab : a ≤ b)
      (he : ∀ t ∈ Ioo a b, t ≠ 1) : (∫ t in a..b, F t) = Y a - Y b := by
    have ic : Icc a b ⊆ Icc 0 (exp T) := Icc_subset_Icc ha.le hb
    have cy : ContinuousOn Y (Icc a b) := (g.mass.mono ic).sub
      ((continuousOn_const.mul (g.flux.mono ic)).div ((g.inverse.mono ic).mul continuousOn_id)
      (fun t ht => (mul_pos (zero_lt_one.trans_le (g.band _ (ic ht))) (ha.trans_le ht.1)).ne'))
    have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Y (-F t) t := by
      have h : t ∈ Ioo 0 (exp T) := ⟨ha.trans ht.1, ht.2.trans_le hb⟩
      exact (screen_source_deriv h.1 (zero_lt_one.trans_le (g.band _ (Ioo_subset_Icc_self h)))
        (g.slope _ h (he _ ht)) (g.dm _ h (he _ ht)) (g.dj _ h)).congr_deriv
        (by unfold F; ring)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cy hd
      (hi a b ha hb hab).neg
    rw [intervalIntegral.integral_neg] at hh
    linarith
  have he : (∫ t in x..exp T, F t) = Y x - Y (exp T) := by
    rcases le_total 1 x with h | h
    · exact eq _ _ hx.1 le_rfl hx.2 (fun _ ht => (h.trans_lt ht.1).ne')
    · have hl := one_le_exp g.duration
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ hx.1 hl h)
        (hi _ _ zero_lt_one le_rfl hl), eq _ _ hx.1 hl h (fun _ ht => ht.2.ne),
        eq _ _ zero_lt_one le_rfl hl (fun _ ht => ht.1.ne')]
      ring
  unfold F Y at he
  rw [g.uv, sub_zero] at he
  rw [he, hj]
  unfold screenSource
  ring

/-- Conversely, every regular positive solution of the split integral equation
with these threshold and normalization conditions gives a running gap. -/
theorem running_of_integral (ht : 0 ≤ T) (cw : ContinuousOn W (Icc 0 (exp T)))
    (hw : ∀ x ∈ Icc 0 (exp T), 1 ≤ W x) (hi : ∀ x ∈ Icc 0 1, 50 ≤ W x)
    (dw : ∀ x ∈ Ioo 0 (exp T), x ≠ 1 → HasDerivAt W (-H x / x) x)
    (hh : ∀ x ∈ Ioo 0 (exp T), H x ∈ Icc 0 1)
    (hl : ∀ x ∈ Ioo 1 (exp T), 1 - 6 / x ≤ H x)
    (cm : ContinuousOn M (Icc 0 (exp T))) (hm : ∀ x ∈ Icc 0 (exp T), 0 < M x)
    (hn : 1 ≤ M 0 ∧ M 1 ≤ 1)
    (he : ∀ x ∈ Ioc 0 (exp T),
      M x = 2.25 / (W x * x) * (∫ y in (0 : ℝ)..x, y * M y / (y + M y ^ 2)) +
        ∫ y in x..exp T, 2.25 / W y * M y / (y + M y ^ 2)) :
    ∃ J, RunningGap T W H M J := by
  let J (x : ℝ) := ∫ y in (0 : ℝ)..x, y * M y / (y + M y ^ 2)
  obtain ⟨cj, cf⟩ := integrands cm hm cw hw
  have dj (x : ℝ) (hx : x ∈ Ioo 0 (exp T)) :
      HasDerivAt J (x * M x / (x + M x ^ 2)) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((cj.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((cj.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cj.continuousAt (Icc_mem_nhds hx.1 hx.2))
  refine ⟨J, ht, cw, hw, hi, dw, hh, hl, cm, ?_, hm, hn, by simp [J], ?_, ?_, dj⟩
  · have hc := intervalIntegral.continuousOn_primitive_interval'
      (cj.intervalIntegrable_of_Icc (μ := volume) (exp_pos T).le) left_mem_uIcc
    rw [uIcc_of_le (exp_pos T).le] at hc
    exact hc
  · have h := he (exp T) ⟨exp_pos _, le_rfl⟩
    rw [intervalIntegral.integral_same, add_zero] at h
    unfold screenSource J
    rw [h]
    ring
  · intro x hx hn'
    have df := intervalIntegral.integral_hasDerivAt_left
      ((cf.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le)
      ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cf.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hp := hx.1
    have hw' := zero_lt_one.trans_le (hw x (Ioo_subset_Icc_self hx))
    have hd : 0 < x + M x ^ 2 := by positivity
    have da := (hasDerivAt_const x (2.25 : ℝ)).fun_div
      ((dw _ hx hn').fun_mul (hasDerivAt_id' x)) (mul_pos hw' hp).ne'
    refine ((((da.fun_mul (dj x hx)).add df).congr_deriv ?_).congr_of_eventuallyEq ?_)
    · unfold screenWeight
      field_simp
      ring
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht' using he _ (Ioo_subset_Ioc_self ht')

end Zitter.MassScale
