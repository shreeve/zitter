/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelShift

/-!
# How much can charge inside a small sphere move an angular level?
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {R : ℝ} {F G W : ℝ → ℝ}

theorem interval_drop (hr : 0 < R) (hR : R ≤ 1)
    (l : Tendsto F atTop (𝓝 0))
    (d : ∀ r, 0 < r → HasDerivAt F (G r) r)
    (v : ∀ r, R ≤ r → G r ≤ 0)
    (j : ∀ r ∈ Icc (1 : ℝ) 2, G r ≤ -a) : a ≤ F R := by
  have h := downstream hr d v
  have b : 0 ≤ F 2 := from_right two_pos l d (fun r u =>
    v r (hR.trans (one_le_two.trans u)))
  have y : AntitoneOn (fun r => F r + a * r) (Icc 1 2) := by
    have t (r : ℝ) (i : 0 < r) := (d r i).add ((hasDerivAt_id' r).const_mul a)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun _ i => (t _ (one_pos.trans_le i.1)).continuousAt.continuousWithinAt)
      (fun _ i => (t _ (one_pos.trans_le (interior_subset i).1)).hasDerivWithinAt) ?_
    intro r i
    linarith only [j r (interior_subset i)]
  have q : F 2 + a * 2 ≤ F 1 + a * 1 :=
    y (left_mem_Icc.mpr one_le_two) (right_mem_Icc.mpr one_le_two) one_le_two
  linarith only [q,b, show F 1 ≤ F R from h (mem_Ici.mpr le_rfl) hR hR]

theorem Channel.exterior_shift (h : Channel k 1 E V P Q) (l : Regular P Q)
    (g : Channel k 1 e W A D) (m : Regular A D) (v : Source V) (w : Source W)
    (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r))
    (he : 0 < e) (i : e ≤ E)
    (hr : 0 < R) (hR : R ≤ 1) (j : ∀ r, R ≤ r → V r = W r)
    (t : ∀ r ∈ Icc (1 : ℝ) 2, c ≤ A r ^ 2) :
    (E - e) * c ≤ A R * D R - Q R / P R * A R ^ 2 := by
  have x := he.trans_le i
  have u := h.square_end l one_pos x.le v p (eventually_gt_atTop _) m.rightP m.rightQ
    (fun _ => (m.rightP.pow 2).div_atTop (scale_infinite v x))
  have d (r : ℝ) (b : R ≤ r) :
      (e - E + V r - W r) * (1 + (Q r / P r) ^ 2) * A r ^ 2 -
      (1 + e - W r) * (D r - Q r / P r * A r) ^ 2 ≤ -((E - e) * A r ^ 2) := by
    have w₁ := mul_nonneg (show 0 ≤ 1 + e - W r from
      by linarith only [he,w.nonpos (hr.trans_le b)]) (sq_nonneg (D r - Q r / P r * A r))
    rw [j r b]
    linarith only [w₁, mul_nonneg (mul_nonneg (sub_nonneg.mpr i) (sq_nonneg (Q r / P r)))
      (sq_nonneg (A r))]
  apply interval_drop hr hR u (fun r s => h.index_square g s (p r s).1)
  · exact fun r b => (d r b).trans (neg_nonpos.mpr
      (mul_nonneg (sub_nonneg.mpr i) (sq_nonneg _)))
  exact fun r b => (d r (hR.trans b.1)).trans (neg_le_neg
    (mul_le_mul_of_nonneg_left (t r b) (sub_nonneg.mpr i)))

end Zitter.BoundElectron
