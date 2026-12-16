/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReviewFlux

/-!
# From the published differential problem to the nonlinear kernel

The infrared zero of x²P fixes the integration constant. Positivity
of the solution then forces a nonnegative integrated mass and a
nonincreasing mass function, so the scale inequalities follow.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {s T : ℝ} {B P : ℝ → ℝ}

namespace RWGap

private theorem lower (r : RWGap s T B P) {x : ℝ} (hx : x ∈ Icc 0 (exp T)) :
    1 ≤ logScreen s x := rw_log_bound r.duration r.band hx

private theorem flux_cont (r : RWGap s T B P) :
    ContinuousOn (rwFlux s P) (Icc 0 (exp T)) :=
  r.trace.neg.div (rw_weight_cont r.duration r.band)
    fun _ hx => (rw_weight_pos hx.1 (r.lower hx)).ne'

private theorem flux_nonneg (r : RWGap s T B P) {x : ℝ} (hx : x ∈ Icc 0 (exp T)) :
    0 ≤ rwFlux s P x := by
  obtain ⟨a, b⟩ := hx
  rcases a.eq_or_lt with h | h
  · rw [← h]
    simp [rwFlux]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (rwFlux s P)
    (fun y => y * B y / (y + B y ^ 2)) h (r.flux_cont.mono (Icc_subset_Icc_right b))
    (fun y hy => rw_flux_deriv hy.1 (r.lower ⟨hy.1.le, hy.2.le.trans b⟩)
      (r.ode _ ⟨hy.1, hy.2.trans_le b⟩))
  have hp := ht.1
  have hb := r.positive t ⟨hp.le, ht.2.le.trans b⟩
  rw [show rwFlux s P 0 = 0 by simp [rwFlux], sub_zero, sub_zero] at he
  have hv : 0 ≤ rwFlux s P x / x := he ▸ (by positivity : 0 ≤ t * B t / (t + B t ^ 2))
  simpa only [zero_mul] using (le_div_iff₀ h).mp hv

theorem upper_one (r : RWGap s T B P) : B 1 ≤ 1 := by
  have h := one_le_exp r.duration
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope B P zero_lt_one
    (r.mass.mono (Icc_subset_Icc_right h))
    fun u hu => r.db u ⟨hu.1, hu.2.trans_le h⟩
  have hv : t ∈ Icc 0 (exp T) := ⟨ht.1.le, ht.2.le.trans h⟩
  have hz := r.flux_nonneg hv
  have hw := rw_weight_pos ht.1.le (r.lower hv)
  have hp := ht.1
  have hs : P t ≤ 0 := by
    rw [← (rw_inverse (P := P) (J := B) ht.1 (r.lower hv)).1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le)
      hz) (sq_nonneg _)
  rw [r.norm, sub_zero, div_one] at he
  linarith

/-- Recover the first-order system on the full interval. No integral
equation or condition on the size of B(1) is assumed. -/
theorem toRunning (r : RWGap s T B P) :
    RunningGap T (logScreen s) logSlope B (rwFlux s P) := by
  refine ⟨r.duration, ?_, fun _ hx => r.lower hx, ?_, fun _ hx _ =>
    (rw_log_deriv s hx.1).1, ?_, ?_, r.mass, r.flux_cont, r.positive,
    ⟨r.norm.ge, r.upper_one⟩, by simp [rwFlux], ?_, ?_, ?_⟩
  · exact continuousOn_const.sub ((continuousOn_const.add continuousOn_id).log
      fun x hx => (by linarith [hx.1] : 0 < 1 + x).ne')
  · intro x hx
    unfold logScreen
    linarith [r.weak, log_le_sub_one_of_pos (show 0 < 1 + x by linarith [hx.1]), hx.2]
  · intro x hx
    exact Ico_subset_Icc_self (rw_slope_range hx.1.le)
  · intro x hx
    have hp := zero_lt_one.trans hx.1
    unfold logSlope
    field_simp
    linarith
  · have he := r.lower (right_mem_Icc.mpr (exp_pos _).le)
    rw [← rw_boundary (exp_pos _) he, (rw_inverse (J := B) (exp_pos _) he).1]
    exact r.uv
  · intro x hx _
    exact (r.db x hx).congr_deriv (rw_inverse (P := P) (J := B) hx.1
      (r.lower (Ioo_subset_Icc_self hx))).1.symm
  · intro x hx
    exact rw_flux_deriv hx.1 (r.lower (Ioo_subset_Icc_self hx)) (r.ode x hx)

end RWGap

end Zitter.MassScale
