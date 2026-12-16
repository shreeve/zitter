/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReviewToGap

/-!
# From the nonlinear kernel to the second-order regulated problem

The smooth log law removes the derivative exception at x=1.
The infrared boundary is the continuous extension of x²B' by zero,
including when B' is defined only in the interior.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {s T : ℝ} {B P J : ℝ → ℝ}

private theorem rw_missing_derivative {x L : ℝ} (hx : x ∈ Ioo 0 L)
    (hc : ContinuousOn B (Icc 0 L)) (hp : ContinuousAt P x)
    (hd : ∀ y ∈ Ioo 0 L, y ≠ x → HasDerivAt B (P y) y) :
    HasDerivAt B (P x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ, hδ, hv⟩ := Metric.continuousAt_iff.mp hp ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ),
    self_mem_nhdsWithin] with y hy hyb hy'
  have hn : y ≠ x := hy'
  rcases hn.lt_or_gt with h | h
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope B P h
      (hc.mono (Icc_subset_Icc hy.1.le hx.2.le))
      (fun u hu => hd u ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩ hu.2.ne)
    rw [slope_comm, slope_def_field, ← he]
    apply hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyb
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope B P h
      (hc.mono (Icc_subset_Icc hx.1.le hy.2.le))
      (fun u hu => hd u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1.ne')
    rw [slope_def_field, ← he]
    apply hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyb
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

theorem RunningGap.toRW (g : RunningGap T (logScreen s) logSlope B J)
    (hs : 107 ≤ s) (ha : 2 ≤ s - T) (hm : B 0 = 1) :
    RWGap s T B (rwSlope s J) := by
  have hw {x : ℝ} (hx : x ∈ Icc 0 (exp T)) := rw_log_bound g.duration ha hx
  have hp (x : ℝ) (hx : x ∈ Ioo 0 (exp T)) :=
    rw_slope_deriv hx.1 (hw (Ioo_subset_Icc_self hx)) (g.dj x hx)
  refine ⟨hs, g.duration, ha, g.mass, g.positive, hm, ?_, ?_, hp, ?_⟩
  · refine ((rw_weight_cont g.duration ha).neg.mul g.flux).congr ?_
    intro x hx
    simp only [Pi.mul_apply, Pi.neg_apply, rwSlope]
    rcases hx.1.eq_or_lt with h | h
    · simp [← h, g.ir]
    · field_simp
  · intro x hx
    by_cases he : x = 1
    · subst x
      exact rw_missing_derivative hx g.mass (hp 1 hx).continuousAt
        (fun y hy hn => g.dm y hy hn)
    · exact g.dm x hx he
  · exact (rw_boundary (exp_pos _) (hw (right_mem_Icc.mpr (exp_pos _).le)) B J).mpr g.uv

/-- Two-way equivalence, for the same mass profile, including the
infrared trace and the zero-source condition at the cutoff. -/
theorem rw_iff (hs : 107 ≤ s) (ha : 2 ≤ s - T) (hm : B 0 = 1) :
    (∃ P, RWGap s T B P) ↔ ∃ J, RunningGap T (logScreen s) logSlope B J := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, h.toRunning⟩
  · rintro ⟨_, h⟩
    exact ⟨_, h.toRW hs ha hm⟩

/-- For every sufficiently weak input the regulated differential
problem has a positive normalized solution. -/
theorem rw_exists (hs : 107 ≤ s) : ∃ T B P, RWGap s T B P := by
  obtain ⟨t, ht, b, j, g, hm⟩ := log_screen_exists hs
  exact ⟨t, b, _, g.toRW hs (by linarith [ht.2]) hm⟩

theorem RWGap.window (r : RWGap s T B P) : s - T ∈ Ioo 4.71348682572 4.713486828001 :=
  r.toRunning.zero_offset (screen_long r.weak r.toRunning (Or.inl rfl)).le (Or.inr rfl)

/-- At the same weak input a prescribed ultraviolet inverse coupling
of five or larger cannot give these boundary data. -/
theorem rw_excluded (h : 5 ≤ s - T) : ¬ RWGap s T B P := by
  intro r
  linarith [r.window.2]

end Zitter.MassScale
