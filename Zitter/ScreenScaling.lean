/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLeading

/-!
# The mean-field exponent and the logarithmic correction

The relative coupling excess η = α_eff / α_c - 1 tends to zero from
above. The limiting log-log exponent of m/Λ is 1/2, yet the squared
mass fraction divided by η tends to zero. A logarithmic power restores
a strictly positive coefficient.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- The log-log exponent and normalized ratios follow from the same
weighted limit, for the effective coupling or the bare input. -/
theorem screen_ratio_limits {T E : ℕ → ℝ} {a : ℝ}
    (h : Tendsto T atTop atTop) (ha : 0 < a)
    (hs : Tendsto (fun i => exp (T i) * E i / T i ^ (5.5 : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun i => -log (E i) / T i) atTop (𝓝 1) ∧
    Tendsto (fun i => log (exp (-T i / 2)) / log (E i)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun i => exp (-T i) / E i) atTop (𝓝 0) ∧
    Tendsto (fun i => exp (-T i) * (-log (E i)) ^ (5.5 : ℝ) / E i) atTop (𝓝 a⁻¹) := by
  have hp : ∀ᶠ i in atTop, 0 < E i := by
    filter_upwards [h.eventually_gt_atTop 0, hs.eventually (lt_mem_nhds ha)] with i ht hi
    rw [lt_div_iff₀ (by positivity), zero_mul] at hi
    exact pos_of_mul_pos_right hi (exp_pos _).le
  have he : Tendsto (fun i => -log (E i) / T i) atTop (𝓝 1) := by
    have hx := (hs.log ha.ne').div_atTop h
    have hr : Tendsto (fun i => log (T i) / T i) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
    have hz := ((hr.const_mul (5.5 : ℝ)).const_sub 1).sub hx
    rw [mul_zero, sub_zero, sub_zero] at hz
    refine hz.congr' ?_
    filter_upwards [hp, h.eventually_gt_atTop 0] with i hi ht
    simp only [Real.log_div (by positivity : exp (T i) * E i ≠ 0)
      (by positivity : T i ^ (5.5 : ℝ) ≠ 0), Real.log_mul (exp_pos _).ne' hi.ne',
      log_exp, Real.log_rpow ht]
    field_simp
    ring
  refine ⟨he, ?_, ?_, ?_⟩
  · have hl := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div he one_ne_zero
    rw [div_one] at hl
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    simp only [Pi.div_apply, log_exp, div_div_eq_mul_div]
    ring
  · have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5.5)).comp h
    refine ((hs.inv₀ ha.ne').div_atTop hr).congr' ?_
    filter_upwards [hp, h.eventually_gt_atTop 0] with i hi ht
    simp only [Function.comp_apply, exp_neg]
    field_simp
  · have hr := he.rpow_const (p := (5.5 : ℝ)) (Or.inl one_ne_zero)
    have hu := (hs.inv₀ ha.ne').mul hr
    rw [Real.one_rpow, mul_one] at hu
    refine hu.congr' ?_
    filter_upwards [hp, h.eventually_gt_atTop 0,
      he.eventually (lt_mem_nhds zero_lt_one)] with i hi ht hn
    rw [lt_div_iff₀ ht, zero_mul] at hn
    simp only [Real.div_rpow hn.le ht.le, exp_neg]
    field_simp

namespace ScreenBranch

variable {B : ℕ → ScreenBranch} {d : ℝ}

/-- Relative excess of the endpoint coupling over the one-species limit. -/
def excess (b : ScreenBranch) (d : ℝ) := d / b.w b.T - 1

/-- Leading coefficient for the relative coupling excess. -/
def coefficient (d : ℝ) := criticalNorm ^ 2 / (10 * criticalMass d ^ 2 * d)

theorem coefficient_pos (hd : 4.5 ≤ d) : 0 < coefficient d := by
  have hp : 0 < d := by linarith
  have hv := critical_norm_pos
  have hm := critical_mass_pos hd
  unfold coefficient
  positivity

theorem excess_pos (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    ∀ᶠ i in atTop, 0 < (B i).excess d := by
  obtain ⟨L, hL⟩ := below_limit hd he
  filter_upwards [h.eventually (eventually_ge_atTop L)] with i hi
  exact sub_pos.mpr ((one_lt_div ((B i).w_pos (right_mem_Icc.mpr (B i).positive.le))).2
    (hL _ hi))

theorem excess_limit (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => (B i).excess d) atTop (𝓝 0) := by
  have hp : 0 < d := by linarith
  have h1 := ((tendsto_const_nhds (x := d)).div (terminal_limit h hd he) hp.ne').sub_const 1
  rw [div_self hp.ne', sub_self] at h1
  exact h1

theorem scaled_excess (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (B i).T * (B i).excess d / (B i).T ^ (5.5 : ℝ))
      atTop (𝓝 (coefficient d)) := by
  have hp : 0 < d := by linarith
  have hl := (leading h hd he).div (terminal_limit h hd he) hp.ne'
  rw [show criticalNorm ^ 2 / (10 * criticalMass d ^ 2) / d = coefficient d by
    unfold coefficient; ring] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  have hw := (B i).w_pos (right_mem_Icc.mpr (B i).positive.le)
  have ht := (B i).positive
  simp only [Pi.div_apply, excess]
  field_simp

theorem log_excess (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => -log ((B i).excess d) / (B i).T) atTop (𝓝 1) :=
  (screen_ratio_limits h (coefficient_pos hd) (scaled_excess h hd he)).1

/-- The log-log exponent stays one half. -/
theorem half_exponent (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => log (exp (-(B i).T / 2)) / log ((B i).excess d))
      atTop (𝓝 (1 / 2)) :=
  (screen_ratio_limits h (coefficient_pos hd) (scaled_excess h hd he)).2.1

/-- The proportionality inferred from a pure square-root law fails. -/
theorem pure_ratio_zero (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (-(B i).T) / (B i).excess d) atTop (𝓝 0) :=
  (screen_ratio_limits h (coefficient_pos hd) (scaled_excess h hd he)).2.2.1

/-- The missing factor in the squared mass law is (-log η)^(11/2). -/
theorem corrected_ratio (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (-(B i).T) * (-log ((B i).excess d)) ^ (5.5 : ℝ) /
      (B i).excess d) atTop (𝓝 (coefficient d)⁻¹) :=
  (screen_ratio_limits h (coefficient_pos hd) (scaled_excess h hd he)).2.2.2

end ScreenBranch

end Zitter.MassScale
