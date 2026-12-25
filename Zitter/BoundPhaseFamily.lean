/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseGlobal

/-!
# A continuous shooting map at every positive radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {k z r s E e a : ℝ} {V u v : ℝ → ℝ}

theorem phase_stability (ha : 0 < a) (hs : a < s) (hr : a < r)
    (du : ∀ r, 0 < r → HasDerivAt u (phaseField k E V r (u r)) r)
    (dv : ∀ r, 0 < r → HasDerivAt v (phaseField k e V r (v r)) r) :
    let K := 2 + 2 * |k| / a
    (u r - v r) ^ 2 ≤ exp ((2 * K + 1) * |r - s|) *
      ((u s - v s) ^ 2 + |E - e| ^ 2) := by
  let p := |E - e|
  let K := 2 + 2 * |k| / a
  let D := fun r => (u r - v r) ^ 2 + p ^ 2
  refine (le_add_of_nonneg_right (sq_nonneg p)).trans
    (growth_estimate (u := D) (M := 2 * K + 1) hs hr ?_)
  intro x hx
  have xp := ha.trans hx
  have l : |phaseField k E V x (u x) - phaseField k e V x (v x)| ≤ K * |u x - v x| + p := by
    refine (abs_sub_le _ (phaseField k E V x (v x)) _).trans (add_le_add
      (phase_lip k E ha hx.le V (u x) (v x)) (le_of_eq ?_))
    simp only [phaseField, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, p]
  have i : HasDerivAt D (2 * (u x - v x) *
      (phaseField k E V x (u x) - phaseField k e V x (v x))) x := by
    refine ((((du x xp).fun_sub (dv x xp)).pow 2).add_const _).congr_deriv ?_
    norm_num
  exact ⟨_, i, shot_distance K p (u x - v x) _ (by unfold K; positivity) l⟩

/-- The shooting family on the whole positive ray, with no assumption
that a bound state exists. The two initial coordinates are the trial
energy and the angle at one fixed radius s. -/
theorem phase_family (k : ℝ) (hs : 0 < s) (hz : 0 < z)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) :
    ∃ f : ℝ × ℝ → ℝ → ℝ, (∀ x, f x s = x.2) ∧
      (∀ x r, 0 < r → HasDerivAt (f x) (phaseField k x.1 V r (f x r)) r) ∧
      ∀ r, 0 < r → Continuous (fun x => f x r) := by
  choose f ini de using fun x : ℝ × ℝ => phase_global k x.1 hs hz w c x.2
  refine ⟨f, ini, de, ?_⟩
  intro r hr
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := min r s / 2
  have ap : 0 < a := by unfold a; positivity
  have ar : a < r := by unfold a; linarith [min_le_left r s]
  have as' : a < s := by unfold a; linarith [min_le_right r s]
  let K := 2 + 2 * |k| / a
  let B (y : ℝ × ℝ) := exp ((2 * K + 1) * |r - s|) *
    ((x.2 - y.2) ^ 2 + |x.1 - y.1| ^ 2)
  have C : Continuous B := by unfold B; fun_prop
  have i (y : ℝ × ℝ) : (f x r - f y r) ^ 2 ≤ B y := by
    simpa only [ini] using
      phase_stability ap as' ar (de x) (de y)
  have j : Tendsto B (𝓝 x) (𝓝 0) := by simpa [B] using C.continuousAt (x := x) |>.tendsto
  have k : Tendsto (fun y => (f x r - f y r) ^ 2) (𝓝 x) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j (fun _ => sq_nonneg _) i
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero, abs_sub_comm (f x r)] using k.sqrt

end Zitter.BoundElectron
