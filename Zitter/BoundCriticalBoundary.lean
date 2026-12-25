/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityCounting

/-!
# The free zero-binding solution and the critical angle at a finite cutoff
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

/-- At energy one the minimal free solution has Q/P = scale / r.
For negative k the scale is -k-1/2. For positive k it vanishes. -/
def freeScale (k : ℝ) := max 0 (-k - 1 / 2)

def target (k : ℝ) (n : ℕ) (r : ℝ) := arctan (freeScale k / r) + n * π

theorem target_plus (hk : 1 ≤ k) (n : ℕ) (r : ℝ) : target k n r = n * π := by
  rw [target,freeScale,max_eq_left (show -k - 1 / 2 ≤ 0 by linarith only [hk]),
    zero_div,arctan_zero,zero_add]

theorem target_minus (hk : 1 ≤ k) (n : ℕ) (r : ℝ) :
    target (-k) n r = arctan ((k - 1 / 2) / r) + n * π := by
  rw [target,freeScale,neg_neg,max_eq_right (by linarith only [hk])]

theorem target_limit (k : ℝ) (n : ℕ) : Tendsto (target k n) atTop (𝓝 (n * π)) := by
  simpa using! (((continuous_arctan.tendsto _).comp
    ((tendsto_const_nhds (x := freeScale k)).div_atTop tendsto_id)).add_const (n * π))

theorem double_atan (x y : ℝ) :
    1 - cos (2 * arctan x) + y * sin (2 * arctan x) =
      2 * x * (x + y) / (1 + x ^ 2) := by
  have h := tan_arctan x
  rw [tan_eq_sin_div_cos,div_eq_iff (cos_arctan_pos _).ne'] at h
  rw [cos_two_mul,sin_two_mul,h,show 2 * (x * cos (arctan x)) * cos (arctan x) =
    2 * x * cos (arctan x) ^ 2 by ring,cos_sq_arctan]
  field_simp
  ring

theorem target_step (k : ℝ) (n : ℕ) (hr : 0 < r) :
    HasDerivAt (target k n) (phaseField k 1 (fun _ => 0) r (target k n r)) r := by
  have d := (hasDerivAt_const r (freeScale k)).div (hasDerivAt_id' r) hr.ne'
  refine (((hasDerivAt_arctan _).comp r d).add_const _).congr_deriv ?_
  rw [target,shift_field,phaseField,sub_zero,double_atan]
  simp only [Pi.div_apply]
  have i : freeScale k * (2 * freeScale k + 2 * k + 1) = 0 := by
    unfold freeScale
    rcases le_total 0 (-k - 1 / 2) with j|j
    · rw [max_eq_right j]
      ring
    rw [max_eq_left j,zero_mul]
  field_simp
  linear_combination -i

end Zitter.BoundElectron.Parity
