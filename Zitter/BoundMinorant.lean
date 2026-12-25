/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNested

/-!
# A global quadratic minorant in squared shell radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {r s : ℝ} {R : ℝ≥0}

def nestedLinear (r s : ℝ) := (3 * r ^ 4 * s / 2 - r ^ 5) / s ^ 3

def nestedQuadratic (r s : ℝ) := (3 * r ^ 4 * s / 4 - 3 * r ^ 5 / 5) / s ^ 5

def minorant (r : ℝ) (R : ℝ≥0) (s : ℝ) :=
  nestedLinear r s * (R : ℝ) ^ 2 - nestedQuadratic r s * (R : ℝ) ^ 4

theorem minorant_coeffs (hr : 0 < r) (hs : r ≤ s) :
    0 ≤ nestedLinear r s ∧ 0 ≤ nestedQuadratic r s := by
  have t := hr.trans_le hs
  have i := mul_le_mul_of_nonneg_left hs (pow_pos hr 4).le
  constructor <;> apply div_nonneg _ (by positivity) <;> linarith only [i, pow_pos hr 5]

theorem minorant_contact (hr : 0 < r) (R : ℝ≥0) :
    minorant r R (max r R) = nestedArea r R := by
  rcases le_total r (R : ℝ) with h|h
  · rw [max_eq_right h, nested_inside hr h]
    have := hr.trans_le h
    unfold minorant nestedLinear nestedQuadratic
    field_simp
    ring
  rw [max_eq_left h, nested_outside h]
  unfold minorant nestedLinear nestedQuadratic
  field_simp
  ring

private theorem minorant_deriv (r : ℝ) (R : ℝ≥0) (hs : 0 < s) :
    HasDerivAt (minorant r R) (3 * r ^ 4 * (s - r) * (R : ℝ) ^ 2 *
      ((R : ℝ) ^ 2 - s ^ 2) / s ^ 6) s := by
  have d := (hasDerivAt_id' s).const_mul (3 * r ^ 4)
  have i := ((d.div_const 2).sub_const (r ^ 5)).div ((hasDerivAt_id' s).pow 3)
    (pow_ne_zero 3 hs.ne')
  have j := ((d.div_const 4).sub_const (3 * r ^ 5 / 5)).div ((hasDerivAt_id' s).pow 5)
    (pow_ne_zero 5 hs.ne')
  refine ((i.mul_const ((R : ℝ) ^ 2)).sub (j.mul_const ((R : ℝ) ^ 4))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- Fix r and R. Maximizing the minorant over s >= r gives contact at
max(r,R), by a derivative with sign determined by R - s. -/
theorem minorant_le (hr : 0 < r) (hs : r ≤ s) (R : ℝ≥0) :
    minorant r R s ≤ nestedArea r R := by
  rw [← minorant_contact hr R]
  rcases le_total s (R : ℝ) with i|i
  · have h : MonotoneOn (minorant r R) (Icc r R) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun _ a => (minorant_deriv r R (hr.trans_le a.1)).continuousAt.continuousWithinAt)
        (fun _ a => (minorant_deriv r R (hr.trans_le (interior_subset a).1)).hasDerivWithinAt)
      intro t ht
      have k := interior_subset ht
      have v := hr.trans_le k.1
      have o := sub_nonneg.mpr k.1
      have p := sub_nonneg.mpr (pow_le_pow_left₀ v.le k.2 2)
      positivity
    rw [max_eq_right (hs.trans i)]
    exact h ⟨hs, i⟩ (right_mem_Icc.mpr (hs.trans i)) i
  have h : AntitoneOn (minorant r R) (Ici (max r R)) := by
    have q (x : ℝ) (hx : x ∈ Ici (max r (R : ℝ))) : 0 < x :=
      hr.trans_le ((le_max_left _ _).trans hx)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun _ a => (minorant_deriv r R (q _ a)).continuousAt.continuousWithinAt)
      (fun _ a => (minorant_deriv r R (q _ (interior_subset a))).hasDerivWithinAt)
    intro t ht
    have k := interior_subset ht
    have v := q t k
    have o := sub_nonneg.mpr ((le_max_left _ _).trans (mem_Ici.mp k))
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ (NNReal.coe_nonneg R)
        ((le_max_right _ _).trans (mem_Ici.mp k)) 2))) (by positivity)
  exact h (mem_Ici.mpr le_rfl) (max_le hs i) (max_le hs i)

end Zitter.BoundElectron
