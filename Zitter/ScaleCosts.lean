/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ActionWeight

/-!
# Sum the costs of field energy and motion separately

At times 4ⁱr the squared radii per unit time have a summable
contribution from the initial radius. Cauchy–Schwarz pairs that
sum with increases of the squared column discrepancy on disjoint
intervals. All constants remain explicit, including at finite time.
-/
noncomputable section
namespace Zitter.SelfField

variable {J V D w : ℝ → ℝ}
variable {r P C A b : ℝ}

private theorem radius_sum (hr : 0 < r) (start : J r ^ 2 ≤ r * V r)
    (inc : ∀ t, 0 < t → (J (4 * t) - J t) ^ 2 ≤ (4 * t - t) * (V (4 * t) - V t))
    (A C : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (A+C*J (4*(4^i*r)))^2 / (4*(4^i*r))) ≤
      3/2 * (A^2/r) + 3*C^2 * V (4^n*r) := by
  let Z (t : ℝ) := (A+C*J t)^2/t
  have step (t : ℝ) (ht : 0 < t) :
      2 * Z (4*t) ≤ Z t + 3*C^2 * (V (4*t)-V t) := by
    have s := scale_step (x := A+C*J t) (c := C) ht (inc t ht)
    rw [show A+C*J t + C*(J (4*t)-J t) = A+C*J (4*t) by ring] at s
    exact s
  have total : (∑ i ∈ Finset.range n, Z (4*(4^i*r))) + Z (4^n*r) ≤
      3/2 * (A^2/r) + 3*C^2 * V (4^n*r) := by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, pow_zero, one_mul]
      unfold Z
      field_simp
      linarith only [sq_nonneg (A-2*C*J r), mul_le_mul_of_nonneg_left start (sq_nonneg C)]
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ', mul_assoc 4]
      linarith only [ih, step (4^n*r) (by positivity)]
  exact le_trans (le_add_of_nonneg_right (by unfold Z; positivity)) total

/-- A finite grid. The cost assumption is required only up to P.
The term 2A²/r is independent of the initial current. -/
theorem scale_costs (hr : 0 < r) (start : J r ^ 2 ≤ r * V r)
    (inc : ∀ t, 0 < t → (J (4 * t) - J t) ^ 2 ≤ (4 * t - t) * (V (4 * t) - V t))
    (mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → D x ≤ D y) (nn : 0 ≤ D r)
    (cost : ∀ t, 0 < t → 4 * t ≤ P → (b * w t) ^ 2 ≤
      4 / 3 * ((A + C * J (4 * t)) ^ 2 / (4 * t)) * (D (4 * t) - D t))
    (n : ℕ) (time : 4 ^ n * r ≤ P) :
    (b * ∑ i ∈ Finset.range n, w (4^i*r))^2 ≤
      (2*(A^2/r) + 4*C^2 * V (4^n*r)) * D P := by
  let f (i : ℕ) := 4/3 * ((A+C*J (4*(4^i*r)))^2 / (4*(4^i*r)))
  let g (i : ℕ) := D (4*(4^i*r)) - D (4^i*r)
  have nf (i : ℕ) (_ : i ∈ Finset.range n) : 0 ≤ f i := by unfold f; positivity
  have ng (i : ℕ) (_ : i ∈ Finset.range n) : 0 ≤ g i :=
    sub_nonneg.mpr (mono (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have each (i : ℕ) (hi : i ∈ Finset.range n) : (b * w (4^i*r))^2 ≤ f i * g i := by
    apply cost _ (by positivity)
    rw [← mul_assoc, ← pow_succ']
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Finset.mem_range.mp hi)) hr.le).trans time
  have lower := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n) nf ng each
  rw [← Finset.mul_sum] at lower
  apply lower.trans
  have sf : (∑ i ∈ Finset.range n, f i) ≤ 2*(A^2/r) + 4*C^2 * V (4^n*r) := by
    unfold f
    rw [← Finset.mul_sum]
    linarith only [radius_sum hr start inc A C n]
  have sg : (∑ i ∈ Finset.range n, g i) ≤ D P := by
    have e : (∑ i ∈ Finset.range n, g i) = D (4^n*r) - D r := by
      simpa only [g, pow_succ', pow_zero, one_mul, mul_assoc] using
        Finset.sum_range_sub (fun i => D (4^i*r)) n
    rw [e]
    exact (sub_le_self _ nn).trans (mono (by positivity) time)
  exact mul_le_mul sf sg (Finset.sum_nonneg ng) ((Finset.sum_nonneg nf).trans sf)

end Zitter.SelfField
