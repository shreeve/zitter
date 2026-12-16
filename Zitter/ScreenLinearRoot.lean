/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenPrimitive
import Zitter.ScreenLinearTest

/-!
# Shooting the exact linear ultraviolet boundary

There is one root in w ≥ 4.5 for every sufficiently large
infrared parameter r. A root also exists when the log interval
T is prescribed instead. Both descriptions have the same limit.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {w l r d : ℝ}

theorem linear_expand (r : ℝ) (hw : 4.5 ≤ w) :
    linearSource r w = 2.25 / w * criticalResidual w *
      (linearPrimitive r - linearPrimitive w) + exp w / criticalMoment w := by
  have hp : 0 < w := by linarith
  unfold linearSource linearMass linearMoment criticalResidual
  field_simp
  ring

/-- The limiting endpoint itself always misses the finite Neumann condition. -/
theorem linear_above (r : ℝ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    0 < linearSource r d := by
  rw [linear_expand r hd, critical_source_zero hd he, mul_zero, zero_mul, zero_add]
  exact div_pos (exp_pos _) (critical_moment_pos hd)

theorem linear_below (hd : 4.5 ≤ d) (he : screenB d = 0) (hw : 4.5 ≤ w)
    (ht : w < d) : ∀ᶠ r in atTop, linearSource r w < 0 := by
  have hp : 0 < w := by linarith
  have hb : screenB w < 0 := by
    have h := screen_b_order hw hd ht
    simp only [he, mul_zero] at h
    exact neg_of_mul_neg_right h (Real.rpow_pos_of_pos hp _).le
  have hc : criticalResidual w < 0 := by
    have hx : w ^ (screenIndex + 1.25) = w ^ (screenIndex + 0.25) * w := by
      rw [← Real.rpow_add_one hp.ne']
      ring_nf
    unfold criticalResidual criticalMass criticalMoment
    rw [hx]
    have hneg := mul_neg_of_pos_of_neg
      (mul_pos (Real.rpow_pos_of_pos hp (screenIndex + 0.25)) hp) hb
    convert div_neg_of_neg_of_pos hneg (by norm_num : (0 : ℝ) < 2.25) using 1
    ring
  have ha := mul_pos (show 0 < 2.25 / w by positivity) (neg_pos.mpr hc)
  filter_upwards [primitive_infinite.eventually
    (eventually_gt_atTop (linearPrimitive w + exp w / criticalMoment w /
      (2.25 / w * -criticalResidual w)))] with r hr
  rw [linear_expand r hw]
  have hx := (div_lt_iff₀ ha).mp ((lt_sub_iff_add_lt').mpr hr)
  linarith

private theorem linear_bracket (hd : 4.5 ≤ d) (he : screenB d = 0) : 4.5 < d := by
  linarith [(tricomi_limit_iff.mp ⟨hd, he⟩).1.1]

theorem linear_root (hd : 4.5 ≤ d) (he : screenB d = 0) :
    ∀ᶠ r in atTop, ∃! l, l ∈ Icc 4.5 r ∧ linearSource r l = 0 := by
  have hp := linear_bracket hd he
  filter_upwards [linear_below hd he le_rfl hp, eventually_ge_atTop d] with r hlo hr
  have hc : ContinuousOn (linearSource r) (Icc 4.5 d) :=
    fun w hw => (linear_source_deriv hw.1).continuousAt.continuousWithinAt
  obtain ⟨l, hl, hz⟩ := intermediate_value_Icc hd hc (show (0 : ℝ) ∈
    Icc (linearSource r 4.5) (linearSource r d) from ⟨hlo.le, (linear_above r hd he).le⟩)
  have hv : l ∈ Icc 4.5 r := ⟨hl.1, hl.2.trans hr⟩
  exact ⟨l, ⟨hv, hz⟩, fun x hx => (linear_source_order r).injOn hx.1 hv (hx.2.trans hz.symm)⟩

theorem linear_fixed_length (hd : 4.5 ≤ d) (he : screenB d = 0) :
    ∀ᶠ T in atTop, ∃ l ∈ Icc (4.5 : ℝ) d, linearSource (l + T) l = 0 := by
  have hp := linear_bracket hd he
  obtain ⟨r, hr⟩ := eventually_atTop.1 (linear_below hd he le_rfl hp)
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (0 : ℝ)] with T ht ht0
  have hc : ContinuousOn (fun w => linearSource (w + T) w) (Icc 4.5 d) := by
    intro w hw
    have hv : 0 < w := by linarith [hw.1]
    have hs := (primitive_deriv (show 4.5 ≤ w + T by linarith [hw.1])).continuousAt.comp
      (f := fun y => y + T)
      (show ContinuousAt (fun y => y + T) w by fun_prop)
    have h := hs.sub (primitive_deriv hw.1).continuousAt
    have ma := (critical_moment_deriv hv).continuousAt
    have mm := (critical_mass_deriv hv).continuousAt
    have ha := critical_moment_pos hw.1
    have hz : ContinuousAt (fun y : ℝ => 2.25 / y) w :=
      continuousAt_const.div continuousAt_id hv.ne'
    exact (((mm.mul h).add (continuous_exp.continuousAt.div ma ha.ne')).sub
      (hz.mul (ma.mul h))).continuousWithinAt
  exact intermediate_value_Icc hd hc (show (0 : ℝ) ∈
    Icc (linearSource (4.5 + T) 4.5) (linearSource (d + T) d)
    from ⟨(hr _ (by linarith)).le, (linear_above _ hd he).le⟩)

theorem linear_endpoint {R L : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hl : ∀ᶠ i in atTop, L i ∈ Icc 4.5 (R i) ∧ linearSource (R i) (L i) = 0)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto L atTop (𝓝 d) := by
  have hp := linear_bracket hd he
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    let w := max 4.5 ((a + d) / 2)
    have hw : 4.5 ≤ w := le_max_left _ _
    have hwd : w < d := max_lt hp (by linarith)
    have hw0 : a < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [hl, hr.eventually (eventually_ge_atTop d),
      hr.eventually (linear_below hd he hw hwd)] with i hi hu hv
    apply hw0.trans
    by_contra! hn
    exact hv.not_ge (hi.2 ▸ (linear_source_order _).monotoneOn hi.1
      (show w ∈ Icc 4.5 (R i) from ⟨hw, hwd.le.trans hu⟩) hn)
  · intro a ha
    filter_upwards [hl, hr.eventually (eventually_ge_atTop d)] with i hi hu
    refine lt_of_le_of_lt ?_ ha
    by_contra! hn
    have hh := linear_source_order (R i) (show d ∈ Icc 4.5 (R i) from ⟨hd, hu⟩) hi.1 hn
    linarith [hi.2, linear_above (R i) hd he]

end Zitter.MassScale
