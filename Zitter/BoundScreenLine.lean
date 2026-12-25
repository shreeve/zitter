/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenAngles

/-!
# Comparing the component ratio to a moving line
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- Use a linear difference, so the multiplier in the comparison need
not be integrable at either singular endpoint. -/
theorem Channel.line_step (h : Channel k 1 E V P Q) (hr : 0 < r)
    (d : HasDerivAt Y a r) :
    HasDerivAt (fun x => Q x - Y x * P x)
      ((k / r + (1 + E - V r) * Y r) * (Q r - Y r * P r) +
        (E - 1 - V r + 2 * k / r * Y r + (1 + E - V r) * Y r ^ 2 - a) * P r) r := by
  refine ((h.lower r hr).sub (d.mul (h.upper r hr))).congr_deriv ?_
  ring

theorem right_wall (hr : 0 < r)
    (l : Tendsto F atTop (𝓝 0)) (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (w : ∀ x, r ≤ x → 0 < F x → 0 ≤ G x) : F r ≤ 0 := by
  have e : Tendsto (fun x => -positiveSq (F x)) atTop (𝓝 0) := by
    simpa [positiveSq] using (((positiveSq_deriv 0).continuousAt.tendsto.comp l).neg)
  have h : 0 ≤ -positiveSq (F r) := by
    refine from_right (H := fun x => -positiveSq (F x))
      (D := fun x => -(2 * max (F x) 0 * G x)) hr e
      (fun x hx => ((positiveSq_deriv (F x)).comp x (d x hx)).neg) ?_
    intro x hx
    rcases le_or_gt (F x) 0 with y|y
    · rw [max_eq_right y,mul_zero,zero_mul,neg_zero]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (w x hx y))
  by_contra! y
  rw [positiveSq,max_eq_left y.le,neg_nonneg] at h
  exact (mul_pos y y).not_ge h

theorem half_angle (hs : 0 < s) (hu : s ≤ 1 / 2) :
    4 / 5 ≤ root s ∧ ratio s ≤ 1 / 3 := by
  have u : s < 1 := by linarith
  have i : 4 / 5 ≤ root s := by
    nlinarith only [hs,hu,root_sq hs u,root_pos hs u]
  exact ⟨i,by nlinarith only [i,hu,ratio_right s,ratio_pos hs]⟩

/-- A comparison line for the circular state at radii beyond n-1/2. -/
theorem circular_line (hn : 2 ≤ n) (hc : c = n - 1 / 2) (hr : c ≤ r)
    (hs : 0 < s) (hu : s ≤ 1 / 2) (hx : x ≤ 0) :
    let t := ratio s
    let E := root s
    let Y := t + c / r
    0 ≤ -n / r + (1 + E - x) * Y ∧
      0 ≤ E - 1 - x + 2 * -n / r * Y + (1 + E - x) * Y ^ 2 - -c / r ^ 2 := by
  intro t E Y
  have cp : 0 < c := by linarith
  have tp : 0 < t := ratio_pos hs
  have i : 4 / 5 ≤ E := (half_angle hs hu).1
  have ep : 0 < E := by linarith
  have rp := cp.trans_le hr
  have d : c / 2 ≤ 2 * ((1 + E) * c - n) := by
    linarith only [hc,hn,mul_le_mul_of_nonneg_right i cp.le]
  have y : c / r ≤ Y := le_add_of_nonneg_left tp.le
  constructor
  · have w := mul_le_mul (by linarith only [hx] : 1 + E ≤ 1 + E - x) y
      (by positivity) (by linarith only [ep,hx])
    apply le_trans _ (add_le_add_right w _)
    field_simp
    linarith only [cp,d]
  have a : E - 1 + (1 + E) * t ^ 2 = 0 := by
    unfold E t
    linarith only [ratio_balance hs (by linarith : s < 1)]
  have b : 1 - E = s * t := (ratio_left hs (by linarith)).symm
  have j : E - 1 - x + 2 * -n / r * Y + (1 + E - x) * Y ^ 2 - -c / r ^ 2 =
      t / r ^ 2 * (2 * ((1 + E) * c - n) * r - s * c ^ 2) - x * (1 + Y ^ 2) := by
    have u : 2 * n = 2 * c + 1 := by linarith
    unfold Y
    field_simp
    linear_combination r ^ 2 * a - c ^ 2 * b - c * u
  rw [j]
  apply sub_nonneg.mpr
  refine (mul_nonpos_of_nonpos_of_nonneg hx (by positivity)).trans
    (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))
  linarith only [mul_le_mul d hr cp.le (by linarith),mul_le_mul_of_nonneg_right hu (sq_nonneg c)]

end Zitter.BoundElectron
