/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLowest

/-!
# Localization follows from the electron equation and the positive source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E r : ℝ} {V P Q : ℝ → ℝ}

/-- One positive shell of current supplies an exponential upper bound on
the entire tail. The rate need not be known or supplied in advance. -/
theorem Radial.tail_bound (h : Radial m E V P Q) (hm : 0 < m)
    (p : ∀ r, 0 < r → 0 < P r) (u : MonotoneOn (speed P Q) (Ioi 0))
    {s : ℝ} (hs : 0 < s) (hq : 0 < Q s) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ r, s ≤ r →
      density P Q r ≤ K * (r ^ 2 * exp (-c * r)) := by
  let a := speed P Q s
  have ha : 0 < a :=
    div_pos (mul_pos (mul_pos two_pos (p s hs)) hq) (density_positive (p s hs) Q)
  let c := 2 * m * a
  let W (r : ℝ) := r ^ 2 * exp (-c * r)
  have w (r : ℝ) (hr : 0 < r) : 0 < W r := by unfold W; positivity
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt W ((2 / r - c) * W r) r := by
    refine (((hasDerivAt_id' r).pow 2).mul
      (((hasDerivAt_id' r).const_mul (-c)).exp)).congr_deriv ?_
    simp only [W, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  let Z := fun r => density P Q r / W r
  have dh (r : ℝ) (hr : 0 < r) :
      HasDerivAt Z ((2 * (balance P Q r - density P Q r) / r +
        2 * m * (a * density P Q r - flow P Q r)) / W r) r := by
    refine ((h.density_deriv hr).fun_div (d r hr) (w r hr).ne').congr_deriv ?_
    have := w r hr
    unfold c
    field_simp
    ring
  have dec : AntitoneOn Z (Ici s) := by
    apply downstream hs dh
    intro t ht
    have hr := hs.trans_le ht
    have g : a * density P Q t ≤ flow P Q t := by
      rw [← speed_scale (p t hr) Q]
      exact mul_le_mul_of_nonneg_right (u hs hr ht) (density_positive (p t hr) Q).le
    have k := sub_nonpos.mpr ((le_abs_self _).trans (balance_abs P Q t))
    exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two k) hr.le)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr g))) (w t hr).le
  refine ⟨Z s, c, div_pos (density_positive (p s hs) Q) (w s hs),
    by unfold c; positivity, fun r hr => ?_⟩
  exact (div_le_iff₀ (w r (hs.trans_le hr))).mp (dec (mem_Ici.mpr le_rfl) hr hr)

/-- A regular nodeless state is a normalizable electron, with finite mean radius.
The same proof supplies both integration boundary conditions. -/
theorem Radial.localized (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (c : ConcaveOn ℝ (Ioi 0) (effective V))
    (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m) : Localized P Q := by
  have hm := hE.trans he
  have o := h.flow_order d v c p hE he
  obtain ⟨s, hs, hq⟩ := h.lower_some d v p ((neg_lt_zero.mpr hm).trans hE)
  obtain ⟨K, t, k, ht, ht'⟩ := h.tail_bound hm p o.1 hs hq
  obtain ⟨C, hc, e⟩ := h.core_bound hm p o.2 hs rfl
  have q := h.lower_lt_upper d v p hE he hs
  have bf : 0 < fraction P Q s :=
    div_pos (sub_pos.mpr (pow_lt_pow_left₀ q.2 q.1 (by decide : 2 ≠ 0)))
      (density_positive (p s hs) Q)
  have di (n : ℕ) : IntegrableOn (fun r => r ^ n * density P Q r) (Ioi 0) := by
    have nn : 0 ≤ (n : ℝ) := by positivity
    have z₀ := (power_int (s := 2 * fraction P Q s + n)
      (by linarith) (show 0 < 2 * m by positivity)).integrable.const_mul C
    have z₁ := (power_int (s := 2 + (n : ℝ)) (by linarith) ht).integrable.const_mul K
    have cont : ContinuousOn (fun r => r ^ n * density P Q r) (Ioi 0) :=
      fun _ hr => ((continuousAt_id.pow n).mul (h.density_cont hr)).continuousWithinAt
    refine Integrable.mono' (z₀.add z₁) (cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    rw [Real.norm_of_nonneg (mul_nonneg (pow_pos hr n).le (density_positive (p r hr) Q).le),
      Pi.add_apply, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_two]
    rcases le_total r s with hrs | hsr
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left (e r hr hrs) (pow_pos hr n).le).trans_eq ?_
      ring
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      refine (mul_le_mul_of_nonneg_left (ht' r hsr) (pow_pos hr n).le).trans_eq ?_
      ring
  constructor
  · simpa only [pow_zero, one_mul] using di 0
  · simpa only [pow_one] using di 1
  · have z := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 _ ht).const_mul K
    rw [mul_zero] at z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg hr.le (density_positive (p r hr) Q).le
    · filter_upwards [eventually_ge_atTop s] with r hr
      refine (mul_le_mul_of_nonneg_left (ht' r hr) (hs.trans_le hr).le).trans_eq ?_
      norm_num
      ring

end Zitter.BoundElectron
