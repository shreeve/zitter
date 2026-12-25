/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHydrogenBest

/-!
# A reproducible bracket for the best static fit
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ L U : ℝ}

theorem p_balance_bracket (hz : 0 < z) (hu : z < 1) (hm : 0 < M)
    (h : B - M * (1 - channelEnergy (singleShell z 0) 1) = r)
    (i : M * (1 - channelEnergy (singleShell z 0) (-2)) - (B - δ) = r)
    (t : 0 < 1 - (B - δ + L) / M) (v : 0 < 1 - (B - U) / M)
    (w : 1 < 2 * (1 - (B - U) / M) ^ 2)
    (f : (2 * (1 - (B - L) / M) ^ 2 - 1) ^ 2 + 3 < 4 * (1 - (B - δ + L) / M) ^ 2)
    (g : 4 * (1 - (B - δ + U) / M) ^ 2 < (2 * (1 - (B - U) / M) ^ 2 - 1) ^ 2 + 3) :
    r ∈ Ioo L U := by
  let μ := singleShell z 0
  have y : μ.real univ = z := single_total hz.le 0
  have j : 0 < μ.real univ := by rwa [y]
  have k : μ.real univ < 1 := by rwa [y]
  have a := (channel_minimum μ (k := 1) (by norm_num) j k).2.1.1
  have b := (channel_minimum μ (k := -2) (by norm_num) j k).2.1.1
  have o := p_doublet j k
  have u : (2 * channelEnergy μ 1 ^ 2 - 1) ^ 2 + 3 = 4 * channelEnergy μ (-2) ^ 2 := by
    linarith only [o.2.2.2.mpr (by rw [y])]
  change B - M * (1 - channelEnergy μ 1) = r at h
  change M * (1 - channelEnergy μ (-2)) - (B - δ) = r at i
  constructor
  · by_contra! s
    have l : 1 - (B - δ + L) / M ≤ channelEnergy μ (-2) := by
      rw [sub_le_comm,le_div_iff₀ hm]
      linarith only [i,s]
    have m := pow_le_pow_left₀ t.le l 2
    have d : channelEnergy μ 1 ≤ 1 - (B - L) / M := by
      rw [le_sub_comm,div_le_iff₀ hm]
      linarith only [h,s]
    have e := pow_le_pow_left₀ (sub_nonneg.mpr o.2.1.le)
      (sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le d 2) two_pos.le) le_rfl) 2
    linarith only [u,m,e,f]
  by_contra! s
  have l : channelEnergy μ (-2) ≤ 1 - (B - δ + U) / M := by
    rw [le_sub_comm,div_le_iff₀ hm]
    linarith only [i,s]
  have m := pow_le_pow_left₀ b.le l 2
  have d : 1 - (B - U) / M ≤ channelEnergy μ 1 := by
    rw [sub_le_comm,le_div_iff₀ hm]
    linarith only [h,s]
  have e := pow_le_pow_left₀ (sub_nonneg.mpr w.le)
    (sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le d 2) two_pos.le) le_rfl) 2
  linarith only [u,m,e,g]

end Zitter.BoundElectron
