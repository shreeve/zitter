/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BallCapacity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial test for the spatial Laplacian

A smooth compact weight χ has a radial primitive with gradient
x χ(x). Scaling the argument in a weighted average then requires
only one integration by parts. The weight is one on a small cube.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g χ φ : Space → ℝ} {i j : Fin 3} {x : Space} {r : ℝ}

private theorem radial_primitive :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ (∀ s, HasDerivAt F (smoothTransition s) s) ∧
      (∀ s ≤ 0, F s = 0) ∧ ∀ s, 0 ≤ F s := by
  let F (s) := ∫ t in (0:ℝ)..s, smoothTransition t
  have h := smoothTransition.continuous
  have d (s) : HasDerivAt F (smoothTransition s) s :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine ⟨F,?_,d,?_⟩
  · refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun s => (d s).differentiableAt, by simp,
      ?_⟩
    rw [show deriv F = smoothTransition from funext fun x => (d x).deriv]
    exact smoothTransition.contDiff (n := 1)
  have z : ∀ s ≤ 0, F s = 0 := by
    intro s hs
    refine Eq.trans (b := ∫ _ in (0:ℝ)..s, (0:ℝ)) ?_ intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hs]
    exact fun t ht => smoothTransition.zero_of_nonpos ht.2
  refine ⟨z, fun s => ?_⟩
  rcases le_total s 0 with hs|hs
  · exact (z s hs).ge
  exact intervalIntegral.integral_nonneg hs (fun x _ => smoothTransition.nonneg x)

/-- A compact C² test with prescribed radial derivative. The radii
here are in the maximum norm on the three spatial coordinates. -/
theorem radial_mean_tests :
    ∃ χ φ : Space → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ x i, pd φ i x = x i * χ x) ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, ‖x‖ ≤ 1 / 2 → χ x = 1) ∧ (∀ x, 2 < ‖x‖ → χ x = 0) ∧
      (∀ x, χ x ≤ 1) ∧ (∀ x, φ x ≤ 0) := by
  obtain ⟨F,hF,d,z,pos⟩ := radial_primitive
  let r := fun x => radius3 x ^ 2
  let u := fun x => 2 - r x
  let χ := smoothTransition ∘ u
  let φ := fun x => (-1 / 2 : ℝ) * F (u x)
  have hr : ContDiff ℝ 2 r := by
    have v : r = fun x => ∑ i, (x i)^2 := funext radius3_sq
    rw [v]
    fun_prop
  have hu : ContDiff ℝ 2 u := contDiff_const.sub hr
  have a : ContDiff ℝ 1 χ := (smoothTransition.contDiff (n := 1)).comp (hu.of_le (by decide))
  have b : ContDiff ℝ 2 φ := contDiff_const.mul (hF.comp hu)
  have inside (x : Space) (v : ‖x‖ ≤ 1 / 2) : χ x = 1 := by
    apply smoothTransition.one_of_one_le
    have l (i) : x i ^ 2 ≤ 1 / 4 := by
      have p : |x i| ≤ 1 / 2 := le_trans (norm_le_pi_norm x i) v
      nlinarith only [sq_abs (x i),pow_le_pow_left₀ (abs_nonneg _) p 2]
    unfold u r
    rw [radius3_sq,Fin.sum_univ_three]
    linarith [l 0,l 1,l 2]
  have far (x : Space) (v : 2 < ‖x‖) : u x ≤ 0 := by
    unfold u r
    nlinarith [v.trans_le (radius3_compare x).1]
  have out (x : Space) (v : 2 < ‖x‖) : χ x = 0 := smoothTransition.zero_of_nonpos (far x v)
  have small {g : Space → ℝ} (l : ∀ x, 2 < ‖x‖ → g x = 0) : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) fun y hy => l _ ?_
    simpa [Metric.mem_closedBall] using hy
  refine ⟨χ,φ,a,small out,b,small (fun y hy => by simp [φ,z _ (far y hy)]),
    ?_,fun _ => smoothTransition.nonneg _,inside,out,fun _ => smoothTransition.le_one _,
    fun x => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pos (u x))⟩
  intro x i
  have w := (hr.differentiable (by decide) x).hasFDerivAt
  have h := (d (u x)).comp_hasFDerivAt x (w.const_sub 2)
  have v : pd r i x = 2 * x i := radius3_sq_pd x i
  unfold pd at v ⊢
  rw [show fderiv ℝ φ x = _ from (h.const_mul (-1 / 2)).fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, v]
  unfold χ
  simp only [Function.comp_apply]
  ring

end Zitter.SelfField
