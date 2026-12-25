/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityNucleus

/-!
# If a doublet ties, its relative angle approaches pi from below
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem sum_limit (f : Mode k n e V F) (g : Mode (-k) (n + 1) e V G) :
    Tendsto (fun x => sin (G x + F x)) atTop (𝓝 (-sin (2 * edge e))) := by
  have a := (continuous_sin.tendsto _).comp (g.far.add f.far)
  rw [show edge e + ((n + 1 : ℕ) : ℝ) * π + (edge e + (n : ℝ) * π) =
    2 * edge e + π + n * (2 * π) by push_cast; ring,sin_add_nat_mul_two_pi,sin_add_pi] at a
  exact a

theorem Pair.speed_pos (h : Pair k e V F G) (a : sin (G r + F r) < 0)
    (l : π ≤ relative k F G r) (u : relative k F G r < 2 * π) : 0 < speed k F G r := by
  have j := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr l) (by linarith only [u])
  rw [sin_sub_pi,neg_nonneg] at j
  exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos two_pos.le a.le)
    (div_nonpos_of_nonpos_of_nonneg j (cos_arctan_pos _).le))
    (div_pos h.pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h.pos)))

theorem Pair.tie (h : Pair k e V F G) (f : Mode k n e V F) (g : Mode (-k) (n + 1) e V G)
    (hr : 0 < r) : response k F G r < 0 := by
  have i := paired_limit f g
  rw [add_sub_cancel_right] at i
  obtain ⟨R,j⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (((sum_limit f g).eventually (gt_mem_nhds (neg_lt_zero.mpr (edge_sin f.energy)))).and
      (i.eventually (gt_mem_nhds (show π < 2 * π by linarith only [pi_pos])))))
  refine h.trapped ?_ hr
  filter_upwards [eventually_ge_atTop R] with x hx
  by_contra! t
  obtain ⟨y,l⟩ := exists_gt x
  have w := h.past (j x hx).1 l t
  have d := downstream (H := fun s => -relative k F G s) (j y (hx.trans l.le)).1
    (fun _ hs => (h.relative_step hs).neg) (fun s hs => by
      have a := j s ((hx.trans l.le).trans hs)
      exact neg_nonpos.mpr (h.speed_pos a.2.1 (h.past (j _ hx).1 (l.trans_le hs) t).le a.2.2).le)
  apply w.not_ge
  apply ge_of_tendsto i
  filter_upwards [eventually_ge_atTop y] with s hs using
    neg_le_neg_iff.mp (d (mem_Ici.mpr le_rfl) hs hs)

end Zitter.BoundElectron.Parity
