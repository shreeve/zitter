/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelCore

/-!
# Continuity of the first energy of each angular sector along shells
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {R S : ℝ}

theorem channel_shell_stable (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hR : 0 < R) (hS : 0 < S) :
    |channelEnergy (singleShell z R.toNNReal) k - channelEnergy (singleShell z S.toNNReal) k| ≤
      z * |R⁻¹ - S⁻¹| := by
  have h (r : ℝ) (hr : 0 < r) :
      |shells (singleShell z R.toNNReal) r - shells (singleShell z S.toNNReal) r| ≤
        z * |R⁻¹ - S⁻¹| := by
    rw [simple_potential hz hR.le, simple_potential hz hS.le, inverse_max hr hR,
      inverse_max hr hS, neg_sub_neg, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hz]
    apply mul_le_mul_of_nonneg_left _ hz.le
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (R⁻¹ - S⁻¹))] using
      abs_min_sub_min_le_max r⁻¹ R⁻¹ r⁻¹ S⁻¹
  have p (x : ℝ≥0) : 0 < (singleShell z x).real univ := by rwa [single_total hz.le]
  have q (x : ℝ≥0) : (singleShell z x).real univ < 1 := by rwa [single_total hz.le]
  refine abs_le.mpr ⟨?_, channel_shift hk (p _) (q _) (p _) (q _)
    (fun r hr => (abs_le.mp (h r hr)).2)⟩
  rw [neg_le, neg_sub]
  exact channel_shift hk (p _) (q _) (p _) (q _) (fun r hr => by
    rw [← neg_sub, neg_le]
    exact (abs_le.mp (h r hr)).1)

theorem channel_shell_continuous (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    ContinuousOn (fun x : ℝ => channelEnergy (singleShell z x.toNNReal) k) (Ici 0) := by
  intro R hR
  rcases (mem_Ici.mp hR).eq_or_lt with d|d
  · subst R
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, Real.toNNReal_zero]
    obtain ⟨f, t, b⟩ := channel_core_control hk hz hu
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with r hr i
    have j := b r hr (le_of_lt i) (singleShell z r.toNNReal) (single_total hz.le _)
      (fun s hs => by
        rw [simple_potential hz (mem_Ioi.mp hr).le, max_eq_left hs, point, neg_div,
          div_eq_mul_inv])
    rw [Real.dist_eq, abs_of_nonneg j.1]
    exact j.2
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have c : ContinuousAt (fun r => z * |r⁻¹ - R⁻¹|) R := by have := d.ne'; fun_prop
  have u := c.tendsto
  simp only [sub_self, abs_zero, mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [lt_mem_nhds d] with r hr
  rw [Real.dist_eq]
  exact channel_shell_stable hk hz hu hr d

end Zitter.BoundElectron
