/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorBounds

/-!
# Which single spacelike momentum gives the tightest multiplicative bounds?

Allow any positive normalization of the reading. For a universal interval
[L times reading, U times reading] we maximize L/U. The light and heavy
limits compete. Only c = Q²/m² = 2/3 makes their ratios equal.
-/

noncomputable section
namespace Zitter.VectorMoment
open Set Real MeasureTheory Filter Topology

variable {s z r : ℝ}

/-- Least ratio between the moment and the matched spacelike probe. -/
def best : ℝ := sInf (ratio '' Icc 0 1)

theorem best_minimum : IsLeast (ratio '' Icc 0 1) best := by
  obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn ratio_continuous).exists_isLeast
    ((nonempty_Icc.mpr zero_le_one).image ratio)
  rw [best, ha.csInf_eq]
  exact ha

theorem best_bracket : best ∈ Ioo (0.5096691413 : ℝ) 0.5096691414 := by
  obtain ⟨z,hz,e⟩ := best_minimum.1
  exact ⟨e ▸ ratio_lower hz,
    (best_minimum.2 (mem_image_of_mem ratio (Ioo_subset_Icc_self test_interior))).trans_lt
      ratio_test⟩

theorem best_pos : 0 < best := by linarith [best_bracket.1]

/-- One finite positive mass attains the lower constant. -/
theorem best_attained : ∃ s : ℝ, 0 < s ∧ moment s = best * exchange (2/3) s := by
  obtain ⟨z,hz,e⟩ := best_minimum.1
  have hlt : ratio z < 1 := by linarith [best_bracket.2]
  have h₀ : 0 < z := hz.1.lt_of_ne (by rintro rfl; linarith [ratio_zero])
  have h₁ : z < 1 := hz.2.lt_of_ne (by rintro rfl; linarith [ratio_one])
  let s := (2/3)*z/(1-z)
  have x := sub_pos.mpr h₁
  have hs : 0 < s := by unfold s; positivity
  have inv : mix s = z := by
    unfold mix
    rw [div_eq_iff (by positivity)]
    unfold s
    field_simp
    ring
  exact ⟨s, hs, by rw [moment_factor hs.le, inv, e, mul_comm]⟩

theorem one_probe (hs : 0 ≤ s) :
    best * exchange (2/3) s ≤ moment s ∧ moment s ≤ exchange (2/3) s := by
  have h := Ico_subset_Icc_self (mix_range hs)
  have pos := (exchange_pos (c := 2/3) (by norm_num) hs).le
  rw [moment_factor hs, mul_comm best]
  exact ⟨mul_le_mul_of_nonneg_left (best_minimum.2 (mem_image_of_mem ratio h)) pos,
    mul_le_of_le_one_right pos (ratio_le_one h)⟩

private theorem exchange_tail {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s => s * exchange c s) atTop (𝓝 c) := by
  have t : Tendsto (fun s : ℝ => c + s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have e := ((tendsto_const_nhds (x := c^2)).div_atTop t).const_sub c
  rw [sub_zero] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [exchange]
  field_simp
  ring

/-- The familiar heavy-vector coefficient, now a consequence of the normalized kernel. -/
theorem moment_tail : Tendsto (fun s => s * moment s) atTop (𝓝 (2/3)) := by
  have e := (exchange_tail (c := 2/3) (by norm_num)).mul ratio_heavy
  rw [mul_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [moment_factor hs, mul_assoc]

private theorem endpoint_cost {c U : ℝ} (hc : 0 < c)
    (upper : ∀ s, 0 ≤ s → moment s ≤ U * exchange c s) : 1 ≤ U ∧ 2/3 ≤ U*c := by
  have e := upper 0 le_rfl
  rw [moment_zero, exchange, add_zero, div_self hc.ne', mul_one] at e
  refine ⟨e, le_of_tendsto_of_tendsto moment_tail ((exchange_tail hc).const_mul U) ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [mul_left_comm U]
  exact mul_le_mul_of_nonneg_left (upper s hs) hs

/-- For every universal two-sided calibration, L/U ≤ best. Equality forces
c = 2/3, L = best, U = 1. The bounds and equality case are attained by one_probe.
This is optimality among single exchange readings with proportional bounds. -/
theorem unique_probe {c L U : ℝ} (hc : 0 < c)
    (bounds : ∀ s, 0 ≤ s → L * exchange c s ≤ moment s ∧ moment s ≤ U * exchange c s) :
    1 ≤ U ∧ L ≤ best * U ∧ (L = best * U → c = 2/3 ∧ L = best ∧ U = 1) := by
  obtain ⟨hU,hu⟩ := endpoint_cost hc (fun s hs => (bounds s hs).2)
  obtain ⟨x,hx,ex⟩ := best_attained
  have pos := exchange_pos hc hx.le
  have pair := (bounds x hx.le).1
  rw [ex] at pair
  have slack : 0 ≤ (U-1)*c*(2/3) + (U*c-2/3)*x := by
    have a : 0 ≤ U-1 := sub_nonneg.mpr hU
    have b : 0 ≤ U*c-2/3 := sub_nonneg.mpr hu
    positivity
  have comp : exchange (2/3) x ≤ U * exchange c x := by
    unfold exchange
    field_simp
    linarith
  have eq : L ≤ best * U := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact pair.trans (mul_le_mul_of_nonneg_left comp best_pos.le)
  refine ⟨hU, eq, fun e => ?_⟩
  rw [e, mul_assoc] at pair
  have exactCost := comp.antisymm (le_of_mul_le_mul_left pair best_pos)
  unfold exchange at exactCost
  field_simp at exactCost
  have tight : U = 1 := by
    by_contra hn
    have h := sub_pos.mpr (hU.lt_of_ne (Ne.symm hn))
    linarith [mul_pos h hc, mul_nonneg (sub_nonneg.mpr hu) hx.le]
  subst U
  exact ⟨by apply le_antisymm <;> nlinarith, by simpa using e, rfl⟩

/-- Arbitrary positive spectral measures, including continua and atoms.
The exchange reading only needs to be finite. There is no assumption of finite
total spectral mass. A signed difference of two spectra need not satisfy this bound. -/
theorem spectral_probe (μ : Measure ℝ) (support : ∀ᵐ s ∂μ, 0 ≤ s)
    (finite : Integrable (exchange (2 / 3)) μ) :
    Integrable moment μ ∧ best * (∫ s, exchange (2/3) s ∂μ) ≤ (∫ s, moment s ∂μ) ∧
    (∫ s, moment s ∂μ) ≤ ∫ s, exchange (2/3) s ∂μ := by
  have cont : Continuous (fun s : ℝ => moment (max 0 s)) :=
    moment_continuous.comp_continuous (by fun_prop) (fun _ => mem_Ici.mpr (le_max_left _ _))
  have meas : AEStronglyMeasurable moment μ := by
    apply cont.aestronglyMeasurable.congr
    filter_upwards [support] with s hs
    simp only [max_eq_right hs]
  have im : Integrable moment μ := by
    apply finite.mono' meas
    filter_upwards [support] with s hs
    have e := one_probe hs
    have h0 := (mul_pos best_pos (exchange_pos (c := 2/3) (by norm_num) hs)).le.trans e.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact e.2
  refine ⟨im, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae (finite.const_mul best) im (support.mono fun _ hs => (one_probe hs).1)
  · exact integral_mono_ae im finite (support.mono fun _ hs => (one_probe hs).2)

/-- A positive point mass realizes each individual comparison. In particular
the universal bounds cannot be tightened by allowing arbitrary positive measures.
The unit point measure gives a nonzero reading at positive c and s. -/
theorem point_probe (s c : ℝ) :
    (∫ u, moment u ∂Measure.dirac s) = moment s ∧
      (∫ u, exchange c u ∂Measure.dirac s) = exchange c s := by
  simp

/-- Positivity matters. A subtraction of two positive spectra can cancel
the exchange reading exactly while retaining a nonzero magnetic change. -/
theorem signed_counterexample :
    ∃ s > (0:ℝ), ∃ a > (0:ℝ), exchange (2/3) s - a * exchange (2/3) 0 = 0 ∧
      moment s - a * moment 0 < 0 := by
  obtain ⟨s,hs,e⟩ := best_attained
  have h := exchange_pos (c := 2/3) (by norm_num) hs.le
  refine ⟨s, hs, _, h, ?_, ?_⟩
  · norm_num [exchange]
  · rw [moment_zero, e, mul_one, sub_neg]
    exact mul_lt_of_lt_one_left h (by linarith [best_bracket.2])

end Zitter.VectorMoment
