/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPrediction

/-!
# Shooting for the nodeless state of an arbitrary spherical source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- The equation for y = Q/P while P is positive. -/
def ratioField (m E : ℝ) (V : ℝ → ℝ) (r y : ℝ) :=
  E - m - V r - 2 / r * y + (m + E - V r) * y ^ 2

/-- Auxiliary extension to the entire real line for the initial-value
problem. The trapped solution is proved to stay in the original interval. -/
def trim (z y : ℝ) := max 0 (min y (ratio z))

def shot (m E z : ℝ) (V : ℝ → ℝ) (r y : ℝ) :=
  ratioField m E V r (trim z y)

variable {m E z r x y a b : ℝ} {V : ℝ → ℝ}

theorem trim_bounds (hz : 0 < z) (hu : z < 1) (x : ℝ) :
    0 ≤ trim z x ∧ trim z x ≤ ratio z ∧ trim z x ≤ 1 := by
  have t : trim z x ≤ ratio z := max_le (ratio_pos hz).le (min_le_right _ _)
  exact ⟨le_max_left _ _, t, t.trans (ratio_lt_one hz hu).le⟩

theorem trim_fixed (h : x ∈ Icc 0 (ratio z)) : trim z x = x := by
  rw [trim, min_eq_left h.2, max_eq_right h.1]

theorem trim_outside (hz : 0 < z) :
    (x ≤ 0 → trim z x = 0) ∧ (ratio z ≤ x → trim z x = ratio z) := by
  exact ⟨fun h => max_eq_left ((min_le_left _ _).trans h),
    fun h => by rw [trim, min_eq_right h, max_eq_right (ratio_pos hz).le]⟩

theorem trim_dist (z x y : ℝ) : |trim z x - trim z y| ≤ |x - y| := by
  unfold trim
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

theorem potential_continuous (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    ContinuousOn V (Ioi 0) := by
  refine ((c.continuousOn isOpen_Ioi).div continuousOn_id.neg (fun _ h =>
    neg_ne_zero.mpr (mem_Ioi.mp h).ne')).congr ?_
  intro t ht
  rw [Pi.div_apply, effective, Pi.neg_apply, id_eq, mul_div_cancel_left₀ _
    (neg_ne_zero.mpr (mem_Ioi.mp ht).ne')]

theorem shot_continuous (c : ContinuousOn V (Ioi 0)) (m E z x : ℝ) :
    ContinuousOn (fun r => shot m E z V r x) (Ioi 0) := by
  have q : ContinuousOn (fun r : ℝ => 2 / r) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ h => (mem_Ioi.mp h).ne')
  exact ((continuousOn_const.sub c).sub (q.mul continuousOn_const)).add
    ((continuousOn_const.sub c).mul continuousOn_const)

theorem potential_absolute (ha : 0 < a) (ar : a ≤ r) (hz : 0 < z)
    (v : point z r ≤ V r ∧ V r ≤ 0) : |V r| ≤ z / a := by
  rw [abs_of_nonpos v.2]
  have t := v.1
  rw [point, neg_div] at t
  exact (neg_le.mp t).trans (div_le_div_of_nonneg_left hz.le ha ar)

/-- Uniform bound on an interval separated from the origin. -/
theorem shot_bound (m E : ℝ) (ha : 0 < a) (ar : a ≤ r) (hz : 0 < z) (hu : z < 1)
    (v : point z r ≤ V r ∧ V r ≤ 0) (x : ℝ) :
    |shot m E z V r x| ≤ 2 * (|m| + |E| + z / a) + 2 / a := by
  have i := potential_absolute ha ar hz v
  have p := ha.trans_le ar
  have t := trim_bounds hz hu x
  have k : |trim z x| ≤ 1 := by rw [abs_of_nonneg t.1]; exact t.2.2
  have u : |2 / r * trim z x| ≤ 2 / a := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / r)]
    exact (mul_le_of_le_one_right (by positivity) k).trans
      (div_le_div_of_nonneg_left (by norm_num) ha ar)
  have b : |m + E - V r| ≤ |m| + |E| + z / a :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) i)
  have y : |(m + E - V r) * trim z x ^ 2| ≤ |m| + |E| + z / a := by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) k)).trans b
  unfold shot ratioField
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) i)) u)) y).trans_eq ?_)
  ring

end Zitter.BoundElectron
