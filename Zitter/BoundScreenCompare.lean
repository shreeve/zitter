/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenCloud

/-!
# Minimization for potentials with a residual charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem ForceBand.ratio_bound (v : ForceBand Z z V)
    (h : Channel k 1 E V P Q) (l : Regular P Q)
    (he : 0 ≤ E) (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r))
    (hr : 0 < r) :
    |Q r / P r| ≤ 4 + 4 * (1 + 2 * |k|) / z := by
  have a := v.tail
  have y : 1 ≤ 4 + 4 * (1 + 2 * |k|) / z :=
    le_add_of_le_of_nonneg (by norm_num) (by positivity)
  refine abs_le.mpr ⟨?_, ((div_le_one (p r hr).1).mpr (p r hr).2.1).trans y⟩
  rcases h.index with i|i
  · exact (neg_nonpos.mpr (zero_le_one.trans y)).trans
      (div_nonneg ((p r hr).2.2 (by linarith)) (p r hr).1.le)
  have b : z ≤ angularScale 1 E V r :=
    (v.law r hr).1.trans (le_add_of_nonneg_left (by positivity))
  rw [abs_of_pos (zero_lt_one.trans_le i)]
  exact le_trans (neg_le_neg (add_le_add_right (div_le_div_of_nonneg_left
    (by have := zero_lt_one.trans_le i; positivity) a b) _))
      (h.ratio_barrier_of l i one_pos he v.mono (fun _ t => (v.box _ t).2)
        (fun x t => (p x t).1) hr)

/-- The comparison uses only the upper component's positivity and
a bound on Q/P in the reference. The trial may have nodes. -/
theorem Channel.bounded_comparison (h : Channel k 1 E V P Q)
    (p : ∀ r, 0 < r → 0 < P r) (u : ∀ r, 0 < r → |Q r / P r| ≤ a)
    (g : Channel k 1 e W A D) (b : Regular A D)
    (w : ∀ r, 0 < r → V r ≤ W r ∧ W r ≤ 0) (t : -1 < e) :
    E ≤ e := by
  by_contra! y
  have j (r : ℝ) (hr : 0 < r) : 0 < 1 + e - W r := by linarith only [t,(w r hr).2]
  have i (r : ℝ) (hr : 0 < r) : (e - E + V r - W r) * (1 + (Q r / P r) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith only [y,(w r hr).1]) (by positivity)
  have lo : Tendsto (fun x => A x * D x - Q x / P x * A x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (b.leftP.mul b.leftQ).sub (trial_end (Y := fun x => Q x / P x)
      (a := a) b.leftP (by filter_upwards [self_mem_nhdsWithin] with r hr using u r hr))
  have hi : Tendsto (fun x => A x * D x - Q x / P x * A x ^ 2) atTop (𝓝 0) := by
    simpa using! (b.rightP.mul b.rightQ).sub (trial_end (Y := fun x => Q x / P x)
      (a := a) b.rightP (by filter_upwards [eventually_gt_atTop 0] with r hr using u r hr))
  have o := vanish_of_decreasing lo hi (fun r hr => h.index_square g hr (p r hr))
    (fun r hr => sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (i r hr).le
      (sq_nonneg _)).trans (mul_nonneg (j r hr).le (sq_nonneg _))))
  obtain ⟨r,hr,x⟩ := b.live
  have d := sub_eq_zero.mp (o r hr).2
  have f : A r = 0 := by
    by_contra n
    exact (mul_neg_of_neg_of_pos (i r hr) (sq_pos_of_ne_zero n)).not_ge
      ((mul_nonneg (j r hr).le (sq_nonneg _)).trans d.ge)
  rw [f,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,sub_zero] at d
  exact x.resolve_left (not_not.mpr f) (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp d.symm).resolve_left (j r hr).ne'))

end Zitter.BoundElectron
