/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBrackets

/-!
# A quantitative floor for the magnitude of the reduced g shift
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z g e u K A F M p d : ℝ}

/-- A certified minimum magnitude even if only an upper bound
on the energy shift and a lower estimate for the charge term are known. -/
def residualFloor (p d A M : ℝ) :=
  (8 / 3) * (M - 3 * A ^ 2 / d / (p - 1) - 3 * A ^ 2)

theorem residual_lower_arithmetic (hz : 0 < z) (hu : z < 1)
    (hp : 1 < p) (pl : p ≤ 2 * root z) (hd : 0 < d) (dh : d ≤ 1 - root z)
    (ne : 0 ≤ e - root z) (ae : e - root z ≤ A)
    (iu : inferred g = u) (hi : u < 1) (sg : reducedShift z g e ≤ 0)
    (eq : (1 + 2 * u) * (e - root z) - (u - root z) = 2 * F)
    (jm : M ≤ K)
    (avg : (2 * root z - 1) * K ≤ (2 * root z - 1) * F +
      (1 + 2 * u) * ((e - root z) ^ 2 / (1 - root z))) :
    residualFloor p d A M ≤ -reducedShift z g e := by
  have hg := sub_pos.mpr (root_lt_one hz hu)
  have q := sub_pos.mpr hp
  have r : 0 < 2 * root z - 1 := by linarith
  have k : (e - root z) ^ 2 / (1 - root z) ≤ A ^ 2 / d := by gcongr
  have v : K - F ≤ 3 * A ^ 2 / d / (p - 1) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * A ^ 2 / d)
      q (by linarith : p - 1 ≤ 2 * root z - 1))
    rw [le_div_iff₀ r, mul_div_assoc]
    linarith only [avg, k, mul_le_mul_of_nonneg_right hi.le
      (show 0 ≤ (e - root z) ^ 2 / (1 - root z) by positivity)]
  have a : 0 ≤ A := ne.trans ae
  rw [reduced_scale, remainder, iu] at sg ⊢
  have b : u - root z ≤ 3 * A := by
    linarith only [sg, ae, mul_le_mul_of_nonneg_right (root_lt_one hz hu).le ne]
  unfold residualFloor
  linarith only [v, jm, eq, mul_le_mul_of_nonneg_right b ne,
    mul_le_mul_of_nonneg_left ae a]

end Zitter.BoundElectron
