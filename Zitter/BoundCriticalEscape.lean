/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalRatio
import Zitter.BoundParitySegment

/-!
# A supercritical boundary angle cannot stay below the shooting ceiling
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem ratio_escape (ha : 0 < a) (p : ∀ x, a ≤ x → 0 < F x ∧ 0 < 2 + b * F x)
    (q : ∀ x, a ≤ x → G x ≤ 0)
    (d : ∀ x, a ≤ x → HasDerivAt F ((-2 - b * F x + G x) / x) x) : False := by
  have m (r : ℝ) (hr : a ≤ r) : F r ≤ F a := by
    apply neg_le_neg_iff.mp
    refine right_segment (F := fun x => -F x) hr
      (fun _ hx => (d _ hx.1).neg.continuousAt.continuousWithinAt)
      (fun _ hx => (d _ hx.1).neg.hasDerivWithinAt) ?_
    intro x hx
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [q x hx.1,(p x hx.1).2])
      (ha.trans_le hx.1).le)
  let c := min 2 (2 + b * F a)
  have q₀ : 0 < c := lt_min two_pos (p a le_rfl).2
  have i (r : ℝ) (hr : a ≤ r) : c ≤ 2 + b * F r := by
    rcases le_total 0 b with h|h
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg h (p _ hr).1.le))
    exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left (m _ hr) h) _)
  obtain ⟨r,hr,l⟩ := ((eventually_ge_atTop a).and
    ((tendsto_log_atTop.const_mul_atTop q₀).eventually
      (eventually_gt_atTop (F a + c * log a)))).exists
  have t (x : ℝ) (hx : a ≤ x) :=
    ((d x hx).add ((hasDerivAt_log (ha.trans_le hx).ne').const_mul c)).neg
  have y : -(F a + c * log a) ≤ -(F r + c * log r) := by
    refine right_segment (F := fun x => -(F x + c * log x)) hr
      (fun _ hx => (t _ hx.1).continuousAt.continuousWithinAt)
      (fun _ hx => (t _ hx.1).hasDerivWithinAt) ?_
    intro x hx
    rw [← div_eq_mul_inv,← add_div,neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [q x hx.1,i x hx.1])
      (ha.trans_le hx.1).le
  linarith only [y,l,(p r hr).1]

theorem Shot.escape (h : Shot k 1 V F) (ha : 0 < a)
    (p : ∀ x, a ≤ x → V x ≤ 0) (j : target k n a < F a) :
    ∃ x ≥ a, π / 4 + n * π < F x := by
  by_contra! u
  let G := fun x => F x - n * π
  have m (x : ℝ) (hx : a ≤ x) : arctan (freeScale k / x) < G x :=
    lt_sub_iff_add_lt.mpr (h.over_free ha hx (fun _ i => by linarith only [p _ i.1]) j)
  have i (x : ℝ) (hx : a ≤ x) : G x ≤ π / 4 := sub_le_iff_le_add.mpr (u _ hx)
  apply ratio_escape (F := cotRatio G) (b := 2 * k + 1)
    (G := fun x => V x / sin (G x) ^ 2) ha
    (fun _ hx => ratio_gap (ha.trans_le hx) (m _ hx) (i _ hx))
    (fun _ hx => div_nonpos_of_nonpos_of_nonneg (p _ hx) (sq_nonneg _))
  intro x hx
  have l := ha.trans_le hx
  have t : 0 < G x := (arctan_nonneg.mpr
    (div_nonneg (le_max_left _ _) l.le)).trans_lt (m x hx)
  refine cot_step_field l (sin_pos_of_pos_of_lt_pi t (by linarith only [i x hx,pi_pos])) ?_
  refine ((h.step x l).sub_const _).congr_deriv ?_
  rw [← shift_field k 1 V x (G x) n]
  simp [G]

end Zitter.BoundElectron.Parity
