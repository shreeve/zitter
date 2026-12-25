/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGlobal

/-!
# Continuous dependence of the shooting problem on mass and energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r a s M : ℝ} {V u v : ℝ → ℝ}

/-- Two-sided scalar Gronwall estimate on a ray. -/
theorem growth_estimate (hs : a < s) (hr : a < r)
    (d : ∀ x, a < x → ∃ y, HasDerivAt u y x ∧ |y| ≤ M * u x) :
    u r ≤ exp (M * |r - s|) * u s := by
  have i (x : ℝ) (hx : a < x) : HasDerivAt u (deriv u x) x ∧ |deriv u x| ≤ M * u x := by
    obtain ⟨_, b, c⟩ := d x hx
    rw [b.deriv]
    exact ⟨b, c⟩
  have j (C x : ℝ) (hx : a < x) : HasDerivAt (fun t => exp (C * t) * u t)
      (exp (C * x) * (C * u x + deriv u x)) x := by
    refine ((((hasDerivAt_id' x).const_mul C).exp).mul (i x hx).1).congr_deriv ?_
    ring
  rcases le_total r s with h|h
  · have b : MonotoneOn (fun t => exp (M * t) * u t) (Ioi a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
        (fun _ x => (j M _ x).continuousAt.continuousWithinAt)
        (fun _ x => (j M _ (interior_subset x)).hasDerivWithinAt) ?_
      intro t ht
      exact mul_nonneg (exp_pos _).le
        (by linarith only [(abs_le.mp (i t (interior_subset ht)).2).1])
    apply le_of_mul_le_mul_left _ (exp_pos (M * r))
    rw [abs_of_nonpos (sub_nonpos.mpr h), ← mul_assoc, ← exp_add,
      show M * r + M * -(r - s) = M * s by ring]
    exact b hr hs h
  · have b : AntitoneOn (fun t => exp (-M * t) * u t) (Ioi a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
        (fun _ x => (j (-M) _ x).continuousAt.continuousWithinAt)
        (fun _ x => (j (-M) _ (interior_subset x)).hasDerivWithinAt) ?_
      intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (by linarith only [(abs_le.mp (i t (interior_subset ht)).2).2])
    apply le_of_mul_le_mul_left _ (exp_pos (-M * r))
    rw [abs_of_nonneg (sub_nonneg.mpr h), ← mul_assoc, ← exp_add,
      show -M * r + M * (r - s) = -M * s by ring]
    exact b hs hr h

theorem shot_distance (K p x y : ℝ) (nk : 0 ≤ K) (b : |y| ≤ K * |x| + p) :
    |2 * x * y| ≤ (2 * K + 1) * (x ^ 2 + p ^ 2) := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have t := mul_le_mul_of_nonneg_left b (abs_nonneg x)
  nlinarith only [t, sq_nonneg (|x| - p), mul_nonneg nk (sq_nonneg p), sq_abs x,
    congrArg (K * ·) (sq_abs x)]

theorem path_stability {n F : ℝ} (ha : 0 < a) (hs : a < s) (hr : a < r)
    (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (du : ∀ r, 0 < r → HasDerivAt u (shot m E z V r (u r)) r)
    (dv : ∀ r, 0 < r → HasDerivAt v (shot n F z V r (v r)) r) :
    let K := 2 * (|m| + |E| + z / a) + 2 / a
    (u r - v r) ^ 2 ≤ exp ((2 * K + 1) * |r - s|) *
      ((u s - v s) ^ 2 + (|m - n| + 2 * |E - F|) ^ 2) := by
  let p := |m - n| + 2 * |E - F|
  let K := 2 * (|m| + |E| + z / a) + 2 / a
  let D := fun r => (u r - v r) ^ 2 + p ^ 2
  refine (le_add_of_nonneg_right (sq_nonneg p)).trans
    (growth_estimate (u := D) (M := 2 * K + 1) hs hr ?_)
  intro x hx
  have xp := ha.trans hx
  have e : |shot m E z V x (u x) - shot n F z V x (v x)| ≤ K * |u x - v x| + p := by
    exact (abs_sub_le _ (shot m E z V x (v x)) _).trans (add_le_add
      (shot_lipschitz m E ha hx.le hz hu (w x xp) (u x) (v x))
      (shot_parameter hz hu m n E F x _ V))
  have i : HasDerivAt D (2 * (u x - v x) *
      (shot m E z V x (u x) - shot n F z V x (v x))) x := by
    refine ((((du x xp).fun_sub (dv x xp)).pow 2).add_const _).congr_deriv ?_
    norm_num
  exact ⟨_, i, shot_distance K p (u x - v x) _ (by unfold K; positivity) e⟩

end Zitter.BoundElectron
