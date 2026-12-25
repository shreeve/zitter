/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTwoMass

/-!
# The exact bottom of a negative angular channel in a Coulomb field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem Channel.circular_square (h : Channel (-k) m E V P Q) (ha : 0 < s) (hu : s < 1)
    (hr : 0 < r) :
    HasDerivAt (fun x => P x * Q x - ratio s * P x ^ 2)
      ((1 + ratio s ^ 2) * (E - m * root s - (V r - point (k * s) r)) * P r ^ 2 -
        (m + E - V r) * (Q r - ratio s * P r) ^ 2) r := by
  refine (((h.upper r hr).mul (h.lower r hr)).sub
    (((h.upper r hr).pow 2).const_mul (ratio s))).congr_deriv ?_
  simp only [point, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linear_combination k * P r ^ 2 * ratio_double ha hu +
    m * r * P r ^ 2 * ratio_balance ha hu

/-- No assumption on radial nodes. The charge in the comparison is k*s. -/
theorem Channel.circular_floor (h : Channel (-k) m E V P Q) (a : Regular P Q)
    (he : -m < E) (ha : 0 < s) (hu : s < 1)
    (v : ∀ x, 0 < x → point (k * s) x ≤ V x ∧ V x ≤ 0) :
    m * root s ≤ E := by
  by_contra! d
  have w (x : ℝ) (hx : 0 < x) : 0 < m + E - V x := by linarith [(v _ hx).2]
  have b (x : ℝ) (hx : 0 < x) :
      (1 + ratio s ^ 2) * (E - m * root s - (V x - point (k * s) x)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith [(v _ hx).1])
  have q := vanish_of_decreasing
    (by simpa using (a.leftP.mul a.leftQ).sub ((a.leftP.pow 2).const_mul (ratio s)))
    (by simpa using (a.rightP.mul a.rightQ).sub ((a.rightP.pow 2).const_mul (ratio s)))
    (fun _ hr => h.circular_square ha hu hr)
    (fun x hx => sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (b _ hx).le
      (sq_nonneg (P x))).trans (mul_nonneg (w x hx).le (sq_nonneg _))))
  obtain ⟨x, hx, t⟩ := a.live
  have e := sub_eq_zero.mp (q _ hx).2
  have p : P x = 0 := by
    by_contra f
    exact (mul_neg_of_neg_of_pos (b _ hx) (sq_pos_of_ne_zero f)).not_ge
      ((mul_nonneg (w x hx).le (sq_nonneg _)).trans_eq e.symm)
  rw [p, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, sub_zero] at e
  exact (mul_pos (w x hx) (sq_pos_of_ne_zero (t.resolve_left (not_not.mpr p)))).ne e

end Zitter.BoundElectron
