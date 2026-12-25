/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpinOrbitMax

/-!
# Boundary control for the opposite-spin comparison
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Channel.circular_origin (h : Channel (-n) 1 E V P Q) (l : Regular P Q)
    (hn : 2 ≤ n) (he : E ∈ Ioo (0 : ℝ) 1) (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (hu : z < 1) :
    Tendsto (fun r => P r ^ 2 / r) (𝓝[>] 0) (𝓝 0) := by
  let F := fun r => exp (2 * r) * P r / r
  let H := fun r => exp (2 * r) / r *
    ((2 + (n - 1) / r) * P r - (1 + E - V r) * Q r)
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F (H r) r := by
    refine (((((hasDerivAt_id' r).const_mul 2).exp).mul
      (h.upper r hr)).div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
    dsimp only [H, Pi.mul_apply]
    field_simp
    ring
  have j : MonotoneOn F (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun _ hr => (d _ hr).continuousAt.continuousWithinAt)
      (fun _ hr => (d _ (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have r₀ := mem_Ioi.mp (interior_subset hr)
    have a : 1 + E - V r ≤ 2 + (n - 1) / r := by
      have b := (w r r₀).1
      rw [point,neg_div] at b
      linarith only [b,he.2,div_le_div_of_nonneg_right
        (show z ≤ n - 1 by linarith) r₀.le]
    exact mul_nonneg (by positivity : 0 ≤ exp (2 * r) / r)
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (p r r₀).2
        (by linarith only [he.1, (w r r₀).2])).trans
          (mul_le_mul_of_nonneg_right a (p r r₀).1.le)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r => F 1 * P r) (𝓝[>] 0) (𝓝 0) by
      simpa using! l.leftP.const_mul (F 1)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using
      div_nonneg (sq_nonneg _) (mem_Ioi.mp hr).le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with r hr t
  have i := mem_Ioi.mp hr
  have y : 1 ≤ exp (2 * r) := Real.one_le_exp_iff.mpr (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (j hr (mem_Ioi.mpr one_pos) (le_of_lt t)) (p r i).1.le)
  unfold F
  rw [div_mul_eq_mul_div, mul_assoc, ← sq]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) y) i.le

theorem scale_limit_zero {L : Filter ℝ} (a : ∀ᶠ r in L, 0 < r)
    (t : Tendsto (fun r => P r ^ 2 / r) L (𝓝 0))
    (he : 0 < e) (v : Source V) :
    Tendsto (fun r => P r ^ 2 / angularScale 1 e V r) L (𝓝 0) := by
  have i (r : ℝ) (hr : 0 < r) : r ≤ angularScale 1 e V r := by
    rw [angularScale_eq]
    exact le_mul_of_one_le_left hr.le (by linarith only [he,v.nonpos hr])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [a] with r hr using div_nonneg (sq_nonneg _) (hr.le.trans (i r hr))
  filter_upwards [a] with r hr using div_le_div_of_nonneg_left (sq_nonneg _) hr (i r hr)

end Zitter.BoundElectron
