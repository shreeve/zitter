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
    Tendsto (fun i => -log ((B i).excess d) / (B i).T) atTop (𝓝 1) := by
  have hx := ((scaled_excess h hd he).log (coefficient_pos hd).ne').div_atTop h
  have hr : Tendsto (fun i => log (B i).T / (B i).T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have hz := ((hr.const_mul (5.5 : ℝ)).const_sub 1).sub hx
  rw [mul_zero, sub_zero, sub_zero] at hz
  refine hz.congr' ?_
  filter_upwards [excess_pos h hd he] with i hi
  have ht := (B i).positive
  simp only [Real.log_div (by positivity : exp (B i).T * (B i).excess d ≠ 0)
    (by positivity : (B i).T ^ (5.5 : ℝ) ≠ 0), Real.log_mul (exp_pos _).ne' hi.ne',
    log_exp, Real.log_rpow ht]
  field_simp
  ring

/-- The log-log exponent stays one half. -/
theorem half_exponent (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => log (exp (-(B i).T / 2)) / log ((B i).excess d))
      atTop (𝓝 (1 / 2)) := by
  have hl := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div (log_excess h hd he) one_ne_zero
  rw [div_one] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, log_exp, div_div_eq_mul_div]
  ring

/-- The proportionality inferred from a pure square-root law fails. -/
theorem pure_ratio_zero (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (-(B i).T) / (B i).excess d) atTop (𝓝 0) := by
  have hl := (scaled_excess h hd he).inv₀ (coefficient_pos hd).ne'
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5.5)).comp h
  refine (hl.div_atTop hr).congr' ?_
  filter_upwards [excess_pos h hd he] with i hi
  have ht := (B i).positive
  simp only [Function.comp_apply, exp_neg]
  field_simp

/-- The missing factor in the squared mass law is (-log η)^(11/2). -/
theorem corrected_ratio (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (-(B i).T) * (-log ((B i).excess d)) ^ (5.5 : ℝ) /
      (B i).excess d) atTop (𝓝 (coefficient d)⁻¹) := by
  have hl := (scaled_excess h hd he).inv₀ (coefficient_pos hd).ne'
  have hr := (log_excess h hd he).rpow_const (p := (5.5 : ℝ)) (Or.inl one_ne_zero)
  have hu := hl.mul hr
  rw [Real.one_rpow, mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [excess_pos h hd he, (excess_limit h hd he).eventually
    (gt_mem_nhds zero_lt_one)] with i hi hu
  have ht := (B i).positive
  have hn := (Real.log_neg hi hu).le
  simp only [Real.div_rpow (neg_nonneg.mpr hn) ht.le, exp_neg]
  field_simp

end ScreenBranch

end Zitter.MassScale
