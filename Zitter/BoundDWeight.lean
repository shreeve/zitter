/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDFactor

/-!
# A rational lower estimate on the reference 3d norm
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

def dWeight (r : ℝ) :=
  (0.8 * (1.22 - 0.0672 * 2.41) * 0.456) * (r ^ 5 * exp (-0.2442 * r)) +
    (0.8 * (1.22 - 0.0672 * 2.41 - 0.0672 / 30 * 0.456)) * (r ^ 6 * exp (-0.2442 * r)) -
    (0.8 * 0.0672 / 30) * (r ^ 7 * exp (-0.2442 * r))

theorem d_weight_le (hg : g ∈ Icc (1.9664 : ℝ) 2) (hv : v ≤ 0.1221)
    (hb : 0.228 ≤ b) (hr : 0 < r) :
    dWeight r ≤ dUpper g v b r ^ 2 := by
  rw [dUpper, mul_pow]
  have h : r ^ 2 + 0.456 * r ≤ (r + b) ^ 2 := by
    linarith only [sq_nonneg b, mul_le_mul_of_nonneg_left hb hr.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  exact le_trans (le_of_eq (by unfold dWeight; ring))
    (mul_le_mul_of_nonneg_right (d_factor_floor hg hv hr) (by positivity))

theorem poly_exp_area (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-0.2442 * r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ n * exp (-0.2442 * r)) =
      (1 / 0.2442) ^ (n + 1) * (n.factorial : ℝ) := by
  have a : 0 < (n : ℝ) + 1 := by positivity
  have t : (0 : ℝ) < 0.2442 := by norm_num
  have w := integral_rpow_mul_exp_neg_mul_Ioi a t
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_add_one] at w
  constructor
  · simpa only [Real.rpow_natCast] using power_int (s := n) (by linarith) t
  simpa only [Real.rpow_natCast, neg_mul] using w

theorem d_weight :
    IntegrableOn dWeight (Ioi 0) ∧ 11260000 ≤ ∫ r in Ioi (0 : ℝ), dWeight r := by
  obtain ⟨i, a⟩ := poly_exp_area 6
  obtain ⟨j, b⟩ := poly_exp_area 7
  obtain ⟨k, c⟩ := poly_exp_area 5
  have l := (k.integrable.const_mul (0.8 * (1.22 - 0.0672 * 2.41) * 0.456)).add
    (i.integrable.const_mul (0.8 * (1.22 - 0.0672 * 2.41 - 0.0672 / 30 * 0.456)))
  simp only [Pi.add_def] at l
  unfold dWeight
  refine ⟨l.sub (j.integrable.const_mul _), ?_⟩
  rw [integral_sub l (j.integrable.const_mul _),
    integral_add (k.integrable.const_mul _) (i.integrable.const_mul _)]
  simp only [integral_const_mul, a, b, c]
  norm_num [Nat.factorial]

end Zitter.BoundElectron
