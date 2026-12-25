/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpinOrbit

/-!
# Uniform stability of the lowest partial-wave energies
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {W : ℝ → ℝ}

theorem Channel.scale_start (h : Channel k 1 e W A D) (b : Regular A D)
    (u : Source W) (hk : 1 ≤ k) (he : -1 < e)
    (g : ∀ r, 0 < r → e - W r ≤ E - V r) :
    Tendsto (fun x => A x ^ 2 / angularScale 1 E V x) (𝓝[>] 0) (𝓝 0) := by
  have p (r : ℝ) (hr : 0 < r) :
      0 < angularScale 1 e W r ∧ angularScale 1 e W r ≤ angularScale 1 E V r := by
    rw [angularScale_eq, angularScale_eq]
    exact ⟨mul_pos (by linarith only [he,u.nonpos hr]) hr,
      mul_le_mul_of_nonneg_right (by linarith only [g r hr]) hr.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.origin_bound b u hk he le_rfl) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (sq_nonneg _) ((p r hr).1.le.trans (p r hr).2)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_le_div_of_nonneg_left (sq_nonneg _) (p r hr).1 (p r hr).2

theorem scale_infinite (v : Source V) (he : 0 < E) :
    Tendsto (angularScale 1 E V) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (add_pos one_pos he))
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact le_add_of_nonneg_right
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr.le) (v.nonpos hr))

theorem channel_shift (hk : k ≤ -1 ∨ 1 ≤ k)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (i : 0 < ν.real univ) (j : ν.real univ < 1)
    (w : ∀ r, 0 < r → shells μ r - shells ν r ≤ c) :
    channelEnergy μ k - channelEnergy ν k ≤ c := by
  obtain ⟨_, y, P, Q, h, l, p, _⟩ := channel_minimum μ hk hz hu
  obtain ⟨_, x, A, D, g, m, q, _⟩ := channel_minimum ν hk i j
  by_contra! a
  have v := (spherical_source μ).1
  have u := (spherical_source ν).1
  have b (r : ℝ) (hr : 0 < r) :
      channelEnergy ν k - shells ν r < channelEnergy μ k - shells μ r := by
    linarith only [a,w r hr]
  have lo := h.square_end l one_pos y.1.le v p self_mem_nhdsWithin m.leftP m.leftQ
    (fun t => g.scale_start m u t (by linarith only [x.1]) (fun r hr => (b r hr).le))
  have hi := h.square_end l one_pos y.1.le v p (eventually_gt_atTop _) m.rightP m.rightQ
    (fun _ => (m.rightP.pow 2).div_atTop (scale_infinite v y.1))
  have rstep (r : ℝ) (hr : 0 < r) :
      (channelEnergy ν k - channelEnergy μ k + shells μ r - shells ν r) *
        (1 + (Q r / P r) ^ 2) * A r ^ 2 -
      (1 + channelEnergy ν k - shells ν r) * (D r - Q r / P r * A r) ^ 2 < 0 :=
    sub_neg.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (by linarith only [b r hr]) (by positivity)) (sq_pos_of_pos (q r hr).1)).trans_le
      (mul_nonneg (by linarith only [x.1,u.nonpos hr]) (sq_nonneg _)))
  exact (rstep 1 one_pos).ne (vanish_of_decreasing lo hi
    (fun r hr => h.index_square g hr (p r hr).1) (fun r hr => (rstep r hr).le) _ one_pos).2

end Zitter.BoundElectron
