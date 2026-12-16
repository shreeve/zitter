/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenShape
import Zitter.ScreenIntegralLimit

/-!
# The leading finite-hierarchy term at the screened critical coupling

Write W for inverse coupling and T for log squared cutoff in reference
mass units. The difference d - W(exp T) is asymptotic to a strictly
positive constant times exp(-T) T^(11/2). The coefficient is common
to all the branches of RunningGap. No derivative of H or choice of
a particular smooth threshold profile enters.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable {B : ℕ → ScreenBranch} {d : ℝ}

theorem det_limit (h : Tendsto (fun i => (B i).T) atTop atTop) :
    Tendsto (fun i => (B i).det (B i).T / (B i).T) atTop (𝓝 (criticalNorm / 10)) := by
  let u (i : ℕ) (x : ℝ) := (B i).det ((B i).T * x) / (B i).T
  have hc (i) : ContinuousOn (u i) (Icc 0 1) :=
    ((B i).det_cont.comp (by fun_prop : ContinuousOn (fun x => (B i).T * x) (Icc 0 1))
      (fun _ hx => (B i).point_mem hx)).div_const _
  have hd (i) (x) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (u i) ((B i).forcing ((B i).T * x)) x := by
    have hp := (B i).positive
    have he := ((B i).det_deriv ((B i).point_open hx)).comp x
      ((hasDerivAt_id' x).const_mul (B i).T)
    refine (he.div_const (B i).T).congr_deriv ?_
    field_simp
  obtain ⟨K, _, hs⟩ := ref_bounds
  have hb (i) (x) (hx : x ∈ Ioo (0 : ℝ) 1) : |deriv (u i) x| ≤ 13 * K := by
    rw [(hd i x hx).deriv]
    obtain ⟨ha, hm, _⟩ := hs _ _ ((B i).point_mem (Ioo_subset_Icc_self hx))
    exact (B i).forcing_le ((B i).point_open hx) ha hm
  have hl := ninth_average (A := criticalNorm) hc
    (fun i x hx => (hd i x hx).differentiableAt) hb (fun x hx =>
      (forcing_limit h hx).congr' (Eventually.of_forall fun i => (hd i x hx).deriv.symm))
  have hz : Tendsto (fun i => u i 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ ((tendsto_const_nhds (x := K)).div_atTop h)
    intro i
    have hp := (B i).positive
    obtain ⟨ha, hm, _⟩ := hs (B i) 0 (left_mem_Icc.mpr hp.le)
    unfold u
    rw [mul_zero, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((B i).det_initial ha hm) hp.le
  simpa only [sub_add_cancel, add_zero, u, mul_one] using hl.add hz

theorem terminal_limit (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => (B i).w (B i).T) atTop (𝓝 d) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => by rw [Real.norm_eq_abs]; exact (B i).law.tricomi_bound (B i).long hd he)
    (screen_error_tendsto.comp h)

theorem mass_cutoff_limit (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => criticalPower (B i).T * (B i).m (B i).T)
      atTop (𝓝 (criticalMass d / criticalNorm)) := by
  have ha := relative_limit h (t := fun i => (B i).T)
    (fun i => right_mem_Icc.mpr (B i).positive.le)
  have hb := (critical_mass_deriv (by linarith : 0 < d)).continuousAt.tendsto.comp
    (terminal_limit h hd he)
  rw [div_eq_mul_one_div]
  refine (hb.mul ha).congr' (Eventually.of_forall fun i => ?_)
  have hv := critical_mass_pos ((B i).w_floor (right_mem_Icc.mpr (B i).positive.le))
  have hp := critical_power_pos (B i).positive
  simp only [Function.comp_apply, relative, refM]
  field_simp

/-- Sharp leading term, from the full nonlinear kernel uniformly over
all admissible one-species screening laws along any sequence T → ∞. -/
theorem leading (h : Tendsto (fun i => (B i).T) atTop atTop)
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (B i).T * (d - (B i).w (B i).T) / (B i).T ^ (5.5 : ℝ))
      atTop (𝓝 (criticalNorm ^ 2 / (10 * criticalMass d ^ 2))) := by
  have hv := critical_mass_pos hd
  have hp := critical_norm_pos
  have hc := critical_source_deriv hd he
  have hs := (continuousAt_dslope_same.mpr hc.differentiableAt).tendsto.comp
    (terminal_limit h hd he)
  rw [dslope_same, hc.deriv] at hs
  have hm := (mass_cutoff_limit h hd he).mul hs
  have hz : criticalMass d / criticalNorm * criticalMass d ≠ 0 := by positivity
  have hl := (det_limit h).div hm hz
  rw [show criticalNorm / 10 / (criticalMass d / criticalNorm * criticalMass d) =
    criticalNorm ^ 2 / (10 * criticalMass d ^ 2) by field_simp] at hl
  refine hl.congr' ?_
  filter_upwards [hm.eventually_ne hz] with i hi
  simp only [Pi.div_apply, Function.comp_apply] at hi ⊢
  rw [(B i).det_boundary hd he, mul_div_cancel_right₀ _ hi]

/-- The tolerance on the rescaled error can be prescribed before the screening law
or either infrared mass normalization is chosen. -/
theorem uniform_leading (hd : 4.5 ≤ d) (he : screenB d = 0) {ε : ℝ} (hp : 0 < ε) :
    ∃ L : ℝ, ∀ b : ScreenBranch, L ≤ b.T →
      |exp b.T * (d - b.w b.T) / b.T ^ (5.5 : ℝ) -
        criticalNorm ^ 2 / (10 * criticalMass d ^ 2)| < ε := by
  by_contra! bad
  choose B hB hb using fun n : ℕ => bad n
  have hh : Tendsto (fun n => (B n).T) atTop atTop :=
    tendsto_atTop_mono hB tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (leading hh hd he) ε hp).exists
  rw [Real.dist_eq] at hn
  exact (hb n).not_gt hn

/-- Every sufficiently long branch approaches the limiting inverse
coupling strictly from below. -/
theorem below_limit (hd : 4.5 ≤ d) (he : screenB d = 0) :
    ∃ L : ℝ, ∀ b : ScreenBranch, L ≤ b.T → b.w b.T < d := by
  have ha := critical_norm_pos
  have hm := critical_mass_pos hd
  have hp : 0 < criticalNorm ^ 2 / (10 * criticalMass d ^ 2) := by positivity
  obtain ⟨L, hL⟩ := uniform_leading hd he hp
  refine ⟨L, fun b hb => ?_⟩
  have ht := b.positive
  have hx : 0 < exp b.T * (d - b.w b.T) / b.T ^ (5.5 : ℝ) :=
    by linarith [(abs_lt.mp (hL b hb)).1]
  rw [lt_div_iff₀ (by positivity), zero_mul] at hx
  exact sub_pos.mp (pos_of_mul_pos_right hx (exp_pos _).le)

end ScreenBranch

end Zitter.MassScale
