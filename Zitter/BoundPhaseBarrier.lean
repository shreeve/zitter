/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseFamily

/-!
# Constant barriers for the angle, in both directions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

theorem scalar_barrier (ha : 0 < a) (ab : a ≤ b) {K : ℝ}
    (d : ∀ r, 0 < r → HasDerivAt F (G r) r) (u : ∀ r ∈ Icc a b, G r ≤ K * |F r|) :
    (F a ≤ 0 → F b ≤ 0) ∧ (0 ≤ F b → 0 ≤ F a) := by
  have i (c r : ℝ) (h : 0 < r) : HasDerivAt (fun x => exp (c * x) * F x)
      (exp (c * r) * (G r + c * F r)) r := by
    refine ((((hasDerivAt_id' r).const_mul c).exp).mul (d _ h)).congr_deriv ?_
    ring
  constructor
  · intro y
    apply nonpos_of_mul_nonpos_right _ (exp_pos (-K * b))
    refine no_entry (F := fun x => exp (-K * x) * F x) ha ab
      (i (-K)) (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le y) ?_
    intro r h v
    have w := u r h
    rw [abs_of_pos (pos_of_mul_pos_right v (exp_pos _).le)] at w
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [w])
  intro y
  apply nonneg_of_mul_nonneg_right _ (exp_pos (K * a))
  apply neg_nonpos.mp
  refine no_return (F := fun x => -(exp (K * x) * F x))
    (D := fun x => -(exp (K * x) * (G x + K * F x))) ha ab (fun x hx => (i K x hx).neg)
    (neg_nonpos.mpr (mul_nonneg (exp_pos _).le y)) ?_
  intro r h v
  have w := u r h
  have l : F r < 0 := neg_of_mul_neg_right (neg_pos.mp v) (exp_pos _).le
  rw [abs_of_neg l] at w
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [w]))

theorem phase_down (ha : 0 < a) (ab : a ≤ b)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (u : ∀ r ∈ Icc a b, phaseField k E V r t ≤ 0) :
    (F a ≤ t → F b ≤ t) ∧ (t ≤ F b → t ≤ F a) := by
  have h := scalar_barrier (F := fun r => F r - t) (K := 2 + 2 * |k| / a) ha ab
    (fun x hx => (d x hx).sub_const t) (fun r h => by
      linarith only [u r h, (abs_le.mp (phase_lip k E ha h.1 V (F r) t)).2])
  simpa only [sub_nonpos, sub_nonneg] using h

theorem phase_up (ha : 0 < a) (ab : a ≤ b)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (u : ∀ r ∈ Icc a b, 0 ≤ phaseField k E V r t) :
    (t ≤ F a → t ≤ F b) ∧ (F b ≤ t → F a ≤ t) := by
  have h := scalar_barrier (F := fun r => t - F r) (K := 2 + 2 * |k| / a) ha ab
    (fun x hx => (d x hx).const_sub t) (fun r h => by
      linarith only [u r h, (abs_le.mp (phase_lip k E ha h.1 V t (F r))).2])
  simpa only [sub_nonpos, sub_nonneg] using h

end Zitter.BoundElectron
