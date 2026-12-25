/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalCompare

/-!
# How a threshold wave escapes the free angular sector
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

def cotRatio (F : ℝ → ℝ) (r : ℝ) := (cos (F r) / sin (F r)) / r

theorem cot_step (d : HasDerivAt F y r) (p : sin (F r) ≠ 0) :
    HasDerivAt (fun x => cos (F x) / sin (F x)) (-y / sin (F r) ^ 2) r := by
  refine (d.cos.div d.sin p).congr_deriv ?_
  congr 1
  linear_combination -y * sin_sq_add_cos_sq (F r)

theorem cot_step_field (hr : 0 < r) (p : 0 < sin (F r))
    (d : HasDerivAt F (phaseField k 1 V r (F r)) r) :
    HasDerivAt (cotRatio F) ((-2 - (2 * k + 1) * cotRatio F r + V r / sin (F r) ^ 2) / r) r := by
  have t := cot_step d p.ne'
  refine (t.div (hasDerivAt_id' _) hr.ne').congr_deriv ?_
  rw [phaseField,cos_two_mul',sin_two_mul,cotRatio]
  field_simp
  linear_combination r * sin_sq_add_cos_sq (F r)

theorem ratio_gap (hr : 0 < r) (a : arctan (freeScale k / r) < x) (b : x ≤ π / 4) :
    0 < cos x / sin x / r ∧ 0 < 2 + (2 * k + 1) * (cos x / sin x / r) := by
  have i := arctan_nonneg.mpr (div_nonneg (le_max_left 0 (-k - 1 / 2)) hr.le)
  have j := i.trans_lt a
  have p := cos_pos_of_mem_Ioo (x := x) ⟨by linarith only [j,pi_pos],
    by linarith only [b,pi_pos]⟩
  have y := sin_pos_of_pos_of_lt_pi j (by linarith only [b,pi_pos])
  have w := div_pos (div_pos p y) hr
  have q := strictMonoOn_tan (arctan_mem_Ioo _) (show x ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith only [j,pi_pos],by linarith only [b,pi_pos]⟩) a
  rw [tan_arctan,tan_eq_sin_div_cos] at q
  have l : freeScale k * (cos x / sin x / r) < 1 := by
    rw [div_lt_div_iff₀ hr p] at q
    field_simp
    linarith only [q]
  have m := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (-k - 1 / 2)) w.le
  unfold freeScale at l
  exact ⟨w,by linarith only [l,m]⟩

end Zitter.BoundElectron.Parity
