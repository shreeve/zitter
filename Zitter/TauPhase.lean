/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Leptonic decay as a dimensionless test of a mass pattern

With the pointlike tree V-A law, massless neutrinos and equal weak
couplings, use t = (p_lepton + p_nu_tau)² / m_tau². The two-body
phase factors and spin-averaged matrix element give the density
below. The rate ratio cancels the common factors.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval


/-- Dimensionless phase factor for x = (m_lepton / m_tau)².
Only the physical interval [0, 1] is used. -/
def tauPhase (x : ℝ) : ℝ :=
  1 - 8 * x + 8 * x ^ 3 - x ^ 4 - 12 * x ^ 2 * log x

theorem tauPhase_endpoints : tauPhase 0 = 1 ∧ tauPhase 1 = 0 := by
  norm_num [tauPhase]

private def decayWeight (x t : ℝ) := 12 * (1 - t) ^ 2 * (t - x) ^ 2 / t

private theorem weight_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (decayWeight x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hc : Continuous (fun t : ℝ => 12 * (1 - t) ^ 2 * (t - x) ^ 2) := by fun_prop
  exact hc.continuousOn.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')

private theorem weight_nonneg (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ decayWeight x t := by
  unfold decayWeight
  positivity

/-- Exact integral of the V-A weight for positive daughter mass. -/
theorem tau_phase_integral {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    (∫ t in x..1, 12 * (1 - t) ^ 2 * (t - x) ^ 2 / t) = tauPhase x := by
  let F (t : ℝ) := 3 * t ^ 4 - 8 * (1 + x) * t ^ 3 + 6 * (1 + 4 * x + x ^ 2) * t ^ 2 -
    24 * (x + x ^ 2) * t + 12 * x ^ 2 * log t
  have h (t : ℝ) (ht : t ∈ uIcc x 1) : HasDerivAt F (decayWeight x t) t := by
    rw [uIcc_of_le hu] at ht
    have hp := hx.trans_le ht.1
    have e := hasDerivAt_id' t
    have e1 := ((e.pow 4).const_mul 3).sub ((e.pow 3).const_mul (8 * (1 + x)))
    have e2 := (e1.add ((e.pow 2).const_mul (6 * (1 + 4 * x + x ^ 2)))).sub
      (e.const_mul (24 * (x + x ^ 2)))
    refine (e2.add ((Real.hasDerivAt_log hp.ne').const_mul (12 * x ^ 2))).congr_deriv ?_
    unfold decayWeight
    norm_num
    field_simp
    ring
  change (∫ t in x..1, decayWeight x t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (weight_integrable hx hu x)]
  unfold F tauPhase
  rw [log_one]
  ring

theorem tau_phase_nonneg {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : 0 ≤ tauPhase x := by
  rw [← tau_phase_integral hx hu]
  exact intervalIntegral.integral_nonneg hu (fun _ ht => weight_nonneg x (hx.le.trans ht.1))

/-- The phase space decreases as the outgoing mass increases. -/
theorem tau_phase_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    tauPhase y ≤ tauPhase x := by
  have hp := hx.trans_le hxy
  rw [← tau_phase_integral hp hy, ← tau_phase_integral hx (hxy.trans hy)]
  change (∫ t in y..1, decayWeight y t) ≤ ∫ t in x..1, decayWeight x t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weight_integrable hx hxy x) (weight_integrable hp hy x)]
  have h : 0 ≤ ∫ t in x..y, decayWeight x t :=
    intervalIntegral.integral_nonneg hxy (fun _ ht => weight_nonneg x (hx.le.trans ht.1))
  refine le_add_of_nonneg_of_le h (intervalIntegral.integral_mono_on hy
    (weight_integrable hp hy y) (weight_integrable hp hy x) ?_)
  intro t ht
  unfold decayWeight
  have ht' := hp.trans_le ht.1
  have he := sub_nonneg.mpr ht.1
  gcongr

/-- The fifth power suppression at threshold has rigorous bounds
on both sides even when cancellation spoils the closed form. -/
theorem tau_phase_threshold {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    2 / 5 * (1 - x) ^ 5 ≤ tauPhase x ∧ x * tauPhase x ≤ 2 / 5 * (1 - x) ^ 5 := by
  let w (t : ℝ) := 12 * (1 - t) ^ 2 * (t - x) ^ 2
  have iw : IntervalIntegrable w volume x 1 := by
    exact (by unfold w; fun_prop : Continuous w).intervalIntegrable _ _
  have hi : (∫ t in x..1, w t) = 2 / 5 * (1 - x) ^ 5 := by
    let F (t : ℝ) := 4 * (1 - x) ^ 2 * (t - x) ^ 3 - 6 * (1 - x) * (t - x) ^ 4 +
      12 / 5 * (t - x) ^ 5
    have h (t : ℝ) (_ : t ∈ uIcc x 1) : HasDerivAt F (w t) t := by
      have e := (hasDerivAt_id' t).sub_const x
      have e1 := ((e.pow 3).const_mul (4 * (1 - x) ^ 2)).sub ((e.pow 4).const_mul (6 * (1 - x)))
      refine (e1.add ((e.pow 5).const_mul (12 / 5))).congr_deriv ?_
      unfold w
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h iw]
    unfold F
    ring
  rw [← hi, ← tau_phase_integral hx hu, ← intervalIntegral.integral_const_mul]
  have id' : IntervalIntegrable (fun t => w t / t) volume x 1 := weight_integrable hx hu x
  have hw (t : ℝ) : 0 ≤ w t := by unfold w; positivity
  constructor
  · apply intervalIntegral.integral_mono_on hu iw id'
    intro t ht
    exact (le_div_iff₀ (hx.trans_le ht.1)).2 (mul_le_of_le_one_right (hw t) ht.2)
  · apply intervalIntegral.integral_mono_on hu (id'.const_mul x) iw
    intro t ht
    rw [← mul_div_assoc, div_le_iff₀ (hx.trans_le ht.1), mul_comm x]
    exact mul_le_mul_of_nonneg_left ht.1 (hw t)

end Zitter.MassScale
