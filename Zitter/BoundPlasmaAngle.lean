/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaTail

/-!
# The exact scaled limit of each threshold angle
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem scaled_comp (t : Tendsto F atTop (𝓝 0))
    (w : Tendsto (fun r => r * F r) atTop (𝓝 b))
    (d : HasDerivAt G a 0) (q : G 0 = 0) :
    Tendsto (fun r => r * G (F r)) atTop (𝓝 (b * a)) := by
  have j := w.mul ((continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp t)
  rw [dslope_same,d.deriv] at j
  apply j.congr'
  filter_upwards with r
  change r * F r * dslope G 0 (F r) = r * G (F r)
  have y := sub_smul_dslope G 0 (F r)
  rw [sub_zero,q,sub_zero,smul_eq_mul] at y
  rw [mul_assoc,y]

theorem scaled_atan (a : ℝ) :
    Tendsto (fun r => r * arctan (a / r)) atTop (𝓝 a) := by
  have t : Tendsto (fun r : ℝ => r * (a / r)) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr using (mul_div_cancel₀ a hr.ne').symm
  simpa using! scaled_comp ((tendsto_const_nhds (x := a)).div_atTop tendsto_id) t
    (hasDerivAt_arctan 0) arctan_zero

theorem margin_close (hk : k ≤ -1 ∨ 1 ≤ k) (i : b < freeScale k) :
    ∃ a, b < a ∧ 0 < margin k a := by
  rcases hk with j|j
  · rw [freeScale,max_eq_right (by linarith only [j])] at i
    obtain ⟨a,t,l⟩ := exists_between (max_lt i (show 0 < -k - 1 / 2 by linarith only [j]))
    exact ⟨a,(le_max_left _ _).trans_lt t,
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr ((le_max_right _ _).trans_lt t))
        (by linarith only [l])⟩
  rw [freeScale,max_eq_left (by linarith only [j])] at i
  obtain ⟨a,t,l⟩ := exists_between (max_lt i (show -1 < (0 : ℝ) by norm_num))
  have u := (le_max_right _ _).trans_lt t
  exact ⟨a,(le_max_left _ _).trans_lt t,mul_pos (neg_pos.mpr l) (by linarith only [u,j])⟩

theorem EdgeShot.scaled (f : EdgeShot k n V F) :
    Tendsto (fun r => r * (F r - n * π)) atTop (𝓝 (freeScale k)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨a,i,j⟩ := margin_close f.index hb
    filter_upwards [eventually_gt_atTop 0,f.low a j,(scaled_atan a).eventually
      (lt_mem_nhds i)] with r hr t l
    exact (mem_Ioi.mp l).trans_le (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr t) hr.le)
  intro b hb
  filter_upwards [eventually_gt_atTop 0,(scaled_atan (freeScale k)).eventually
    (gt_mem_nhds hb)] with r hr i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    (f.high r hr)) hr.le) (mem_Iio.mp i)

end Zitter.BoundElectron.Parity
