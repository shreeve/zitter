/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFamily

/-!
# Two elementary barriers for the extended flow
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {a b t : ℝ} {F D : ℝ → ℝ}

/-- Square of the positive part, differentiable across the join. -/
def positiveSq (x : ℝ) := x * max x 0

theorem positiveSq_deriv (x : ℝ) : HasDerivAt positiveSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with i|rfl|i
  · rw [max_eq_right i.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds i] with r hr
    rw [positiveSq, max_eq_right (mem_Iio.mp hr).le, mul_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have c : ContinuousAt (fun r : ℝ => max r 0) 0 := by fun_prop
    have h : Tendsto (fun r : ℝ => max r 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self] using (c.continuousWithinAt (s := {0}ᶜ)).tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have t : y ≠ 0 := hy
    rw [slope_def_field, positiveSq, positiveSq, zero_mul, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ t]
  · rw [max_eq_left i.le]
    have j : HasDerivAt (fun t : ℝ => t * t) (2 * x) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)
    refine j.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds i] with y hy
    rw [positiveSq, max_eq_left (mem_Ioi.mp hy).le]

theorem no_entry (ha : 0 < a) (h : a ≤ b)
    (df : ∀ t, 0 < t → HasDerivAt F (D t) t)
    (i : F a ≤ 0) (k : ∀ t ∈ Icc a b, 0 < F t → D t ≤ 0) : F b ≤ 0 := by
  have d (t : ℝ) (ht : 0 < t) := (positiveSq_deriv (F t)).comp t (df t ht)
  have u : AntitoneOn (positiveSq ∘ F) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun _ ht => (d _ (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun _ ht => (d _ (ha.trans_le (interior_subset ht).1)).hasDerivWithinAt) ?_
    intro t ht
    rcases le_or_gt (F t) 0 with j|j
    · rw [max_eq_right j, mul_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (k t (interior_subset ht) j)
  by_contra! n
  have q := u (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  simp only [Function.comp_apply, positiveSq, max_eq_right i, max_eq_left n.le, mul_zero] at q
  exact (mul_pos n n).not_ge q

theorem no_return (ha : 0 < a) (h : a ≤ b)
    (df : ∀ t, 0 < t → HasDerivAt F (D t) t)
    (i : F b ≤ 0) (k : ∀ t ∈ Icc a b, 0 < F t → 0 ≤ D t) : F a ≤ 0 := by
  have d (t : ℝ) (ht : 0 < t) := (positiveSq_deriv (F t)).comp t (df t ht)
  have u : MonotoneOn (positiveSq ∘ F) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun _ ht => (d _ (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun _ ht => (d _ (ha.trans_le (interior_subset ht).1)).hasDerivWithinAt) ?_
    intro t ht
    rcases le_or_gt (F t) 0 with j|j
    · rw [max_eq_right j, mul_zero, zero_mul]
    · exact mul_nonneg (by positivity) (k t (interior_subset ht) j)
  by_contra! n
  have q := u (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  simp only [Function.comp_apply, positiveSq, max_eq_right i, max_eq_left n.le, mul_zero] at q
  exact (mul_pos n n).not_ge q

theorem no_excursion {g : ℝ → ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (df : ∀ t, 0 < t → HasDerivAt F (D t) t)
    (i : F a ≤ 0) (j : F b ≤ 0) (o : MonotoneOn g (Ioi 0))
    (k : ∀ s, 0 < s → 0 < F s → D s = g s) : F t ≤ 0 := by
  rcases le_total (g t) 0 with v|v
  · apply no_entry ha ht.1 df i
    intro r hr h
    rw [k r (ha.trans_le hr.1) h]
    exact (o (ha.trans_le hr.1) (ha.trans_le ht.1) hr.2).trans v
  apply no_return (ha.trans_le ht.1) ht.2 df j
  intro r hr h
  rw [k r (ha.trans_le (ht.1.trans hr.1)) h]
  exact v.trans (o (ha.trans_le ht.1) (ha.trans_le (ht.1.trans hr.1)) hr.1)

end Zitter.BoundElectron
