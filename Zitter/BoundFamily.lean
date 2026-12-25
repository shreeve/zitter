/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGrowth

/-!
# A continuous shooting map at every positive radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r s m : ℝ} {V : ℝ → ℝ}

/-- The shooting family on the whole positive ray, with no assumption
that a bound state exists. The two initial coordinates are the trial
energy and the lower/upper component ratio at one fixed radius s. -/
theorem continuous_family (m : ℝ) (hs : 0 < s) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) :
    ∃ f : ℝ × ℝ → ℝ → ℝ, (∀ x, f x s = x.2) ∧
      (∀ x r, 0 < r → HasDerivAt (f x) (shot m x.1 z V r (f x r)) r) ∧
      ∀ r, 0 < r → Continuous (fun x => f x r) := by
  choose f ini de using fun x : ℝ × ℝ => path_global m x.1 hs hz hu w c x.2
  refine ⟨f, ini, de, ?_⟩
  intro r hr
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := min r s / 2
  have ap : 0 < a := by unfold a; positivity
  have ar : a < r := by unfold a; linarith [min_le_left r s]
  have as' : a < s := by unfold a; linarith [min_le_right r s]
  let K := 2 * (|m| + |x.1| + z / a) + 2 / a
  let B (y : ℝ × ℝ) := exp ((2 * K + 1) * |r - s|) *
    ((x.2 - y.2) ^ 2 + (2 * |x.1 - y.1|) ^ 2)
  have C : Continuous B := by unfold B; fun_prop
  have i (y : ℝ × ℝ) : (f x r - f y r) ^ 2 ≤ B y := by
    simpa only [ini, sub_self, abs_zero, zero_add] using
      path_stability ap as' ar hz hu w (de x) (de y)
  have j : Tendsto B (𝓝 x) (𝓝 0) := by simpa [B] using C.continuousAt (x := x) |>.tendsto
  have k : Tendsto (fun y => (f x r - f y r) ^ 2) (𝓝 x) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j (fun _ => sq_nonneg _) i
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero, abs_sub_comm (f x r)] using k.sqrt

end Zitter.BoundElectron
