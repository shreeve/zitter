/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMean

/-!
# Controlling the origin from the magnetic response
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E r s b : ℝ} {V P Q : ℝ → ℝ}

/-- The smaller the radius, the larger the scalar fraction. Up to the shell
where it reaches b, the probability is bounded by a power times an exponential. -/
theorem Radial.core_bound (h : Radial m E V P Q) (hm : 0 < m)
    (p : ∀ r, 0 < r → 0 < P r) (f : AntitoneOn (fraction P Q) (Ioi 0))
    (hs : 0 < s) (e : fraction P Q s = b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ s →
      density P Q r ≤ C * (r ^ (2 * b) * exp (-(2 * m) * r)) := by
  let W (r : ℝ) := r ^ (2 * b) * exp (-(2 * m) * r)
  have w (r : ℝ) (hr : 0 < r) : 0 < W r := by unfold W; positivity
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt W ((2 * b / r - 2 * m) * W r) r := by
    refine ((Real.hasDerivAt_rpow_const (p := 2 * b) (Or.inl hr.ne')).mul
      (((hasDerivAt_id' r).const_mul (-(2 * m))).exp)).congr_deriv ?_
    unfold W
    rw [Real.rpow_sub_one hr.ne']
    ring
  let Z := fun r => density P Q r / W r
  have dh (r : ℝ) (hr : 0 < r) :
      HasDerivAt Z ((2 * (balance P Q r - b * density P Q r) / r +
        2 * m * (density P Q r - flow P Q r)) / W r) r := by
    refine ((h.density_deriv hr).fun_div (d r hr) (w r hr).ne').congr_deriv ?_
    have := w r hr
    field_simp
    ring
  have inc : MonotoneOn Z (Ioc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun t ht => (dh t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (dh t (interior_subset ht).1).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have g : b * density P Q t ≤ balance P Q t := by
      rw [← e, ← fraction_scale (p t ht'.1) Q]
      exact mul_le_mul_of_nonneg_right (f ht'.1 hs ht'.2) (density_positive (p t ht'.1) Q).le
    exact div_nonneg (add_nonneg (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr g))
      ht'.1.le) (mul_nonneg (by positivity) (sub_nonneg.mpr
      ((le_abs_self _).trans (flow_abs P Q t))))) (w t ht'.1).le
  refine ⟨Z s, div_pos (density_positive (p s hs) Q) (w s hs), fun r hr hrs => ?_⟩
  exact (div_le_iff₀ (w r hr)).mp (inc ⟨hr, hrs⟩ ⟨hs, le_rfl⟩ hrs)

/-- Weight of the nth inverse radial moment. -/
def invPower (n : ℕ) (r : ℝ) : ℝ := (r ^ n)⁻¹

theorem invPower_nonneg (n : ℕ) (hr : 0 < r) : 0 ≤ invPower n r :=
  (inv_pos.mpr (pow_pos hr n)).le

theorem invPower_order (n : ℕ) : AntitoneOn (invPower n) (Ioi 0) := by
  intro r hr s _ h
  exact inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ (mem_Ioi.mp hr).le h n)

/-- The inverse moments used below exist. This is deduced from b > 1/2,
equivalent to g > 4/3. No cutoff or assumed contact probability. -/
theorem Radial.inverse_int (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (hm : 0 < m) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0)) (hb : 1 / 2 < betaMean P Q)
    {n : ℕ} (hn : n ≤ 2) :
    IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0) := by
  obtain ⟨s, hs, e⟩ := h.mean_shell d l p
  obtain ⟨C, hc, t⟩ := h.core_bound hm p f hs e
  have c : ContinuousOn (fun r => invPower n r * density P Q r) (Ioi 0) := by
    intro r hr
    exact (((continuousAt_id.pow n).inv₀ (pow_ne_zero n (mem_Ioi.mp hr).ne')).mul
      (h.density_cont hr)).continuousWithinAt
  have he : -1 < 2 * betaMean P Q - n := by
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    linarith
  have ht := (power_int he (by positivity : 0 < 2 * m)).integrable.const_mul C
  apply Integrable.mono' (ht.add (l.norm.integrable.const_mul (invPower n s)))
    (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  have w := density_positive (p r hr) Q
  rw [Real.norm_of_nonneg (mul_nonneg (invPower_nonneg n hr) w.le), Pi.add_apply]
  rcases le_total r s with hrs | hsr
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (invPower_nonneg n hs) w.le)
    rw [Real.rpow_sub hr, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left (t r hr hrs) (invPower_nonneg n hr)).trans_eq ?_
    unfold invPower
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (invPower_order n hs hr hsr) w.le

theorem Radial.core_boundary (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (hm : 0 < m) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0)) (hb : 1 / 2 < betaMean P Q) :
    Tendsto (fun r => density P Q r / r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s, hs, e⟩ := h.mean_shell d l p
  obtain ⟨C, _, t⟩ := h.core_bound hm p f hs e
  let z := 2 * betaMean P Q - 1
  have hz : 0 < z := by unfold z; linarith
  have c : ContinuousAt (fun r : ℝ => C * (r ^ z * exp (-(2 * m) * r))) 0 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const 0 z (Or.inr hz.le)).mul
      (by fun_prop))
  have td := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [Real.zero_rpow hz.ne', zero_mul, mul_zero] at td
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds td ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (density_positive (p r hr) Q).le (mem_Ioi.mp hr).le
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
      with r hr hsr
    have h' := mem_Ioi.mp hr
    unfold z
    rw [Real.rpow_sub_one h'.ne']
    refine (div_le_div_of_nonneg_right (t r h' (mem_Iio.mp hsr).le) h'.le).trans_eq ?_
    ring

end Zitter.BoundElectron
