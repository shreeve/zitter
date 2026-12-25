/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShot

/-!
# Solving the extended initial value problem on every finite interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E z r x y a b s : ℝ} {V : ℝ → ℝ}

theorem shot_lipschitz (m E : ℝ) (ha : 0 < a) (ar : a ≤ r) (hz : 0 < z) (hu : z < 1)
    (v : point z r ≤ V r ∧ V r ≤ 0) (x y : ℝ) :
    |shot m E z V r x - shot m E z V r y| ≤
      (2 * (|m| + |E| + z / a) + 2 / a) * |x - y| := by
  have t := trim_bounds hz hu x
  have q := trim_bounds hz hu y
  have b : |m + E - V r| ≤ |m| + |E| + z / a :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (potential_absolute ha ar hz v))
  have i : |trim z x + trim z y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg t.1 q.1)]
    linarith [t.2.2, q.2.2]
  have g : |2 / r| ≤ 2 / a := by
    rw [abs_of_pos (div_pos (by norm_num) (ha.trans_le ar))]
    exact div_le_div_of_nonneg_left (by norm_num) ha ar
  have d : shot m E z V r x - shot m E z V r y =
      ((m + E - V r) * (trim z x + trim z y) - 2 / r) * (trim z x - trim z y) := by
    unfold shot ratioField
    ring
  rw [d, abs_mul]
  refine mul_le_mul ?_ (trim_dist z x y) (abs_nonneg _) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul, mul_comm 2 (|m| + |E| + z / a)]
  exact add_le_add (mul_le_mul b i (abs_nonneg _) (by positivity)) g

theorem shot_parameter (hz : 0 < z) (hu : z < 1) (m n E F r x : ℝ) (V : ℝ → ℝ) :
    |shot m E z V r x - shot n F z V r x| ≤ |m - n| + 2 * |E - F| := by
  have t := trim_bounds hz hu x
  have w := pow_le_one₀ t.1 t.2.2 (n := 2)
  have d : shot m E z V r x - shot n F z V r x =
      (1 + trim z x ^ 2) * (E - F) - (1 - trim z x ^ 2) * (m - n) := by
    unfold shot ratioField
    ring
  rw [d, add_comm |m - n|]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + trim z x ^ 2),
    abs_of_nonneg (sub_nonneg.mpr w)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith [sq_nonneg (trim z x)]))

theorem finite_path (m E : ℝ) (ha : 0 < a) (hs : s ∈ Ioo a b) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) (x : ℝ) :
    ∃ f : ℝ → ℝ, f s = x ∧
      ∀ r ∈ Ioo a b, HasDerivAt f (shot m E z V r (f r)) r := by
  let t : Icc a b := ⟨s, Ioo_subset_Icc_self hs⟩
  let K : ℝ≥0 := ⟨2 * (|m| + |E| + z / a) + 2 / a, by positivity⟩
  let A : ℝ≥0 := ⟨K * max (b - s) (s - a), mul_nonneg K.coe_nonneg
    ((sub_pos.mpr hs.2).le.trans (le_max_left _ _))⟩
  have i : IsPicardLindelof (shot m E z V) t x A 0 K K := by
    refine ⟨?_, fun y _ => (shot_continuous c m E z y).mono (fun _ hr => ha.trans_le hr.1),
      fun r hr y _ => ?_, ?_⟩
    · intro r hr
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [Real.dist_eq, Real.dist_eq]
      exact shot_lipschitz m E ha hr.1 hz hu (w r (ha.trans_le hr.1)) u v
    · rw [Real.norm_eq_abs]
      exact shot_bound m E ha hr.1 hz hu (w r (ha.trans_le hr.1)) y
    · rw [NNReal.coe_zero, sub_zero]
      exact le_rfl
  obtain ⟨f, u, d⟩ := i.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, u, fun r hr => (d r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)⟩

end Zitter.BoundElectron
