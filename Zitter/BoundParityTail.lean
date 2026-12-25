/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityFlow

/-!
# The decaying sector is necessary for a bound state
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem Electric.above_zero (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (b : e ∈ channelLevels k V) : 0 < e := by
  obtain ⟨i,A,D,f,c⟩ := b
  have y := screen_point v.pos v.subcritical
  obtain ⟨x,j,l,P,Q,g,h,w⟩ := y.minimum hk
  have a := single_total v.pos.le 0
  have p := (channel_minimum (singleShell z 0) hk (by rw [a]; exact v.pos)
    (by rw [a]; exact v.subcritical)).2.1.1
  rw [← l.unique (point_least hk v.pos v.subcritical)] at p
  exact p.trans_le (g.bounded_comparison (fun _ hr => (w _ hr).1)
    (fun _ hr => y.ratio_bound g h j.1 w hr) f c v.box i)

theorem Shot.same_direction (u : Shot k e V F) (h : Channel k 1 e V P Q)
    (b : Regular P Q) (hr : 0 < r) : P r * sin (F r) = Q r * cos (F r) := by
  let W := area P Q (large k F) (small k F)
  have w : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    simpa using! (b.leftP.mul u.leftQ).sub (b.leftQ.mul u.leftP)
  have t (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x :=
    (same_slope h u.channel hx).congr_deriv (by ring)
  have j := from_left hr w t (fun _ _ _ => le_rfl)
  have i := from_left hr (by simpa using! w.neg : Tendsto (-W) (𝓝[>] 0) (𝓝 0))
    (fun _ hx => (t _ hx).neg) (fun _ _ _ => neg_nonneg.mpr le_rfl)
  have l := le_antisymm (neg_nonneg.mp i) j
  apply mul_left_cancel₀ (exp_pos (logLength k F r)).ne'
  change W r = 0 at l
  unfold W area large small at l
  linarith only [l]

theorem Shot.tail_sin (u : Shot k e V F) (v : Electric z V Z)
    (he : e ∈ Ico (0 : ℝ) 1) (i : e ∈ channelLevels k V) :
    ∀ᶠ r in atTop, 0 < sin (2 * F r) := by
  obtain ⟨_,P,Q,h,b⟩ := i
  filter_upwards [eventually_gt_atTop 0,tail_flow v h b he,tail_live h b] with r hr p t
  have a : density P Q r * sin (2 * F r) = flow P Q r := by
    rw [sin_two_mul]
    unfold density flow
    linear_combination 2 * (P r * cos (F r) - Q r * sin (F r)) * u.same_direction h b hr +
      2 * P r * Q r * sin_sq_add_cos_sq (F r)
  exact pos_of_mul_pos_right (p.trans_eq a.symm) t.le

end Zitter.BoundElectron.Parity
