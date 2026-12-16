/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenDerivative
import Zitter.ScreenLimit

/-!
# Two one-species thresholds and their finite shift

The regulated logarithm and the full one-loop spacelike polarization
have the same high-energy slope. Hold their low-energy coupling fixed
and compare the cutoff selected by each kernel.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {s T S : ℝ} {W H M J : ℝ → ℝ}

theorem vp_monotone : MonotoneOn vpLog (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => vpSlope x / x)
    (convex_Ici _) vp_log_cont
  · rw [interior_Ici]
    exact fun _ hx => (vp_log_deriv hx).hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    exact div_nonneg (vp_slope_range (le_of_lt hx)).1 (le_of_lt hx)

private theorem vp_upper {x t : ℝ} (ht : 30 ≤ t) (hx : x ∈ Icc 0 (exp t)) :
    vpLog x ≤ t := by
  have he := vp_monotone hx.1 (exp_pos t).le hx.2
  have h := (vp_shift (exp_pos t)).2
  rw [log_exp] at h
  linarith [screen_tail ht]

/-- Shooting works with the massive one-loop threshold, with scale M(0) = 1.
This supplies a second family of nonzero solutions for the common limit. -/
theorem vp_screen_exists (hs : 107 ≤ s) :
    ∃ T ∈ Ioc 86 (s + 5 / 3 - 4.71), ∃ M J,
      RunningGap T (fun x => s - vpLog x) vpSlope M J ∧ M 0 = 1 := by
  let S := s + 5 / 3 - 4.71
  have hc : Icc 0 (exp S) ⊆ Ici 0 := fun _ hx => hx.1
  obtain ⟨h1, h2⟩ := vp_shift (exp_pos S)
  rw [log_exp] at h1 h2
  have hh := screen_tail (t := S) (by unfold S; linarith)
  refine screen_shoot (S := S) (by unfold S; linarith)
    (continuousOn_const.sub (vp_log_cont.mono hc)) (vp_slope_cont.mono hc)
    ?_ ?_ ?_ ?_ ?_ (fun _ hx => vp_slope_range hx.1)
    (fun _ hx => vp_slope_lower (zero_lt_one.trans hx.1))
  · intro x hx
    have he := vp_monotone hx.1 (exp_pos S).le hx.2
    unfold S at *
    linarith
  · intro x hx
    have he := vp_monotone hx.1 (mem_Ici.mpr zero_le_one) hx.2
    have h := (vp_shift zero_lt_one).2
    rw [log_one] at h
    linarith
  · intro x hx
    linarith [vp_upper (t := 86) (by norm_num) hx]
  · unfold S at *
    linarith
  · intro x hx
    exact ((vp_log_deriv hx.1).const_sub s).congr_deriv (by ring)

private theorem vp_tail (t : ℝ) : vpLog (exp t) ∈ Icc (t - 5 / 3) (t - 5 / 3 + 6 / exp t) := by
  simpa only [log_exp] using vp_shift (exp_pos t)

/-- Convert an inverse coupling into a predicted logarithmic hierarchy.
The interval follows from the boundary value problem for each individual
solution. No lepton data are needed to specify the interval. -/
theorem RunningGap.log_scale (g : RunningGap T W H M J) (ht : 86 ≤ T)
    {σ : ℝ} (hl : W (exp T) ∈ Icc (s + σ - T - 6 / exp T) (s + σ - T)) :
    s + σ - T ∈ Ioo 4.71348682572 4.713486828001 := by
  have he := screen_tail (t := T) (by linarith)
  have h := (g.endpoint ht).1
  constructor <;> linarith [hl.1, hl.2, h.1, h.2]

/-- The zero-offset estimate covers the sharp threshold W = s - max(0, log x)
at the cutoff as well as W = s - log(1+x). -/
theorem RunningGap.zero_offset (g : RunningGap T W H M J) (ht : 86 ≤ T)
    (he : W (exp T) = s - T ∨ W (exp T) = logScreen s (exp T)) :
    s - T ∈ Ioo 4.71348682572 4.713486828001 := by
  rw [← add_zero s]
  apply g.log_scale ht
  rw [add_zero]
  rcases he with e | e
  · rw [e]
    exact ⟨sub_le_self _ (by positivity), le_rfl⟩
  · rw [e]
    exact ⟨le_trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (by norm_num) (exp_pos T).le) _)
        (log_screen_tail s T).1, (log_screen_tail s T).2⟩

theorem RunningGap.vp_offset (g : RunningGap T (fun x => s - vpLog x) vpSlope M J)
    (ht : 86 ≤ T) : s + 5 / 3 - T ∈ Ioo 4.71348682572 4.713486828001 := by
  apply g.log_scale ht
  obtain ⟨hp, hq⟩ := vp_tail T
  constructor <;> linarith

/-- At the same infrared coupling the two large hierarchies differ by 5/3
up to a tiny explicit remainder. The comparison of endpoints, independent
of their numerical enclosure, is what controls this difference. -/
theorem screen_threshold_shift {U V : ℝ → ℝ}
    (p : RunningGap T (logScreen s) logSlope M J)
    (q : RunningGap S (fun x => s - vpLog x) vpSlope U V) (ht : 86 ≤ T) (hs : 86 ≤ S) :
    |(S - T) - 5 / 3| < 1 / 10 ^ 20 := by
  have h1 := abs_lt.mp (p.spread q ht hs)
  obtain ⟨h2, h3⟩ := log_screen_tail s T
  obtain ⟨h4, h5⟩ := vp_tail S
  have h6 : 10 ^ 30 ≤ exp (86 : ℝ) := by
    calc
      _ ≤ (2.7 : ℝ) ^ 86 := by norm_num
      _ ≤ (exp 1) ^ 86 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [← exp_natCast_mul]; norm_num
  have h7 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num) (h6.trans (exp_le_exp.mpr ht))
  have h8 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) (h6.trans (exp_le_exp.mpr hs))
  exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- A common weak infrared coupling produces a long branch for both smooth
thresholds. A short branch cannot hide below the domain of the estimate. -/
theorem screen_long (hs : 107 ≤ s) (g : RunningGap T W H M J)
    (he : W (exp T) = logScreen s (exp T) ∨ W (exp T) = s - vpLog (exp T)) :
    86 < T := by
  by_contra! bad
  apply running_gap_excluded (W := W) (H := H) (T := T) (M := M) (J := J) _ g
  rcases he with h | h
  · have hi := (log_screen_tail s T).1
    have hj : 1 / exp T ≤ 1 := (div_le_one (exp_pos T)).mpr (one_le_exp g.duration)
    linarith
  · have hi := vp_upper (t := 86) (by norm_num)
      (show exp T ∈ Icc 0 (exp 86) from ⟨(exp_pos T).le, exp_le_exp.mpr bad⟩)
    linarith

/-- A sharp change in the inferred mass at a fixed cutoff. The ratio
of masses is exp((T-S)/2), in the order massive over regulated. -/
theorem screen_mass_ratio {U V : ℝ → ℝ} (hs : 107 ≤ s)
    (p : RunningGap T (logScreen s) logSlope M J)
    (q : RunningGap S (fun x => s - vpLog x) vpSlope U V) :
    exp ((T - S) / 2) ∈ Ioo 0.4345981 0.4345983 := by
  have h := abs_lt.mp (screen_threshold_shift p q
    (screen_long hs p (Or.inl rfl)).le (screen_long hs q (Or.inr rfl)).le)
  have h1 : 5 - 0.00000001 ≤ 3 * (S - T) := by linarith [h.1]
  have h2 : 3 * (S - T) ≤ 5 + 0.00000001 := by linarith [h.2]
  have lo : (2.718281828 : ℝ) ^ 5 * (1 - 0.00000001) ≤ exp (3 * (S - T)) := by
    have hi := mul_le_mul
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718281828)
        (by linarith [exp_one_gt_d9] : 2.718281828 ≤ exp 1) 5)
      (add_one_le_exp (-0.00000001)) (by norm_num) (by positivity)
    rw [← exp_natCast_mul, ← exp_add] at hi
    exact le_trans (by linarith : _ ≤ exp (5 - 0.00000001)) (exp_le_exp.mpr h1)
  have hi : exp (3 * (S - T)) * (1 - 0.00000001) ≤ (2.718281829 : ℝ) ^ 5 := by
    refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-0.00000001)] :
      1 - 0.00000001 ≤ exp (-0.00000001)) (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.718281829) 5)
    rw [← exp_natCast_mul, exp_le_exp]
    push_cast
    linarith
  have he : exp ((T - S) / 2) ^ 6 = 1 / exp (3 * (S - T)) := by
    rw [← exp_natCast_mul, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 6 (exp_pos _).le
    rw [he, lt_div_iff₀ (exp_pos _)]
    linarith
  · apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    rw [he, div_lt_iff₀ (exp_pos _)]
    linarith

end Zitter.MassScale
