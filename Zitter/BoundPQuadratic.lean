/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCartesianPair

/-!
# An optimal quadratic bound on the splitting in terms of the binding
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ : ℝ}

/-- The constant two is dimensionless. Keeping the positive square
of the splitting, rather than discarding it, removes a denominator. -/
theorem p_quadratic_algebra (he : 0 < e) (j : e < E)
    (p : E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2) (u : E < 1) :
    E - e < 2 * (1 - e) ^ 2 := by
  by_contra! v
  have i := mul_le_mul_of_nonneg_left v he.le
  have w := pow_le_pow_left₀ (by positivity) v 2
  have q := pow_pos (sub_pos.mpr (j.trans u)) 4
  linarith only [i,w,p,q]

/-- Rest energy times the splitting is strictly below twice the
lower-level binding squared for every allowed static charge. -/
theorem p_quadratic (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hm : 0 < M) :
    M * (M * spinOrbitGap μ 1) < 2 * (M * (1 - channelEnergy μ 1)) ^ 2 := by
  have a := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1
  have b := (channel_minimum μ (k := -2) (by norm_num) hz hu).2.1
  have u := p_doublet hz hu
  have t := p_quadratic_algebra a.1 u.1 u.2.2.1 b.2
  rw [spinOrbitGap, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith only [mul_lt_mul_of_pos_left t (sq_pos_of_pos hm)]

/-- A quotient-free lower estimate on the same ratio for point charges. -/
theorem p_quadratic_point (hz : 0 < z) (hu : z < 1) :
    let e := channelEnergy (singleShell z 0) 1
    (1 + e) ^ 2 * (1 - e) ^ 2 < 2 * spinOrbitGap (singleShell z 0) 1 := by
  intro e
  have t := single_total hz.le 0
  have i : 0 < (singleShell z 0).real univ := by rwa [t]
  have j : (singleShell z 0).real univ < 1 := by rwa [t]
  have b := (channel_minimum (singleShell z 0) (k := -2) (by norm_num) i j).2.1
  have u := p_doublet i j
  have v := u.2.2.2.mpr (by rw [t])
  rw [spinOrbitGap, show (1 : ℝ) + 1 = 2 by norm_num]
  unfold e
  linarith only [v,mul_pos (sub_pos.mpr u.1) (sub_pos.mpr b.2),sq_pos_of_pos (sub_pos.mpr u.1)]

end Zitter.BoundElectron
