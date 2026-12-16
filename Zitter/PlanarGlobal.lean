/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarWeight

/-!
# Global solutions of the stationary planar system

Convexity keeps both potentials positive. The weighted spinor
bound then controls their accelerations by a linear comparison.
This yields a compact bound on every finite interval.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q s t T : ℝ} {z : State} {u : ℝ → State}

private theorem planar_bounds {c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : 0 < u 0 2) (k : 0 < u 0 3)
    (r : ∀ {y}, y ∈ Icc (-t) t → 0 < u y 2 ∧ 0 < u y 3 ∧
        (0 ≤ y → -c * u y 2 ≤ u y 4 ∧ -c * u y 3 ≤ u y 5) ∧
        (y ≤ 0 → u y 4 ≤ c * u y 2 ∧ u y 5 ≤ c * u y 3))
    (d : ∀ y ∈ Icc (-t) t, HasDerivAt u (planarSystem m q (u y)) y)
    (hs : s ∈ Icc (-t) t) (ht : t ≤ T) :
    let D := planarWeight (u 0) * exp ((2*m+c)*T)
    let E := exp ((1+q^2*D)*T)
    u s 0^2 ≤ D * u s 3 ∧ u s 1^2 ≤ D * u s 2 ∧
      u s 2^2 + u s 4^2 ≤ (u 0 2^2 + u 0 4^2) * E ∧
      u s 3^2 + u s 5^2 ≤ (u 0 3^2 + u 0 5^2) * E := by
  intro D E
  have hd : 0 ≤ D := by unfold D planarWeight; positivity
  have g (y) (hy : y ∈ Icc (-t) t) :
      0 ≤ u y 2 ∧ 0 ≤ u y 3 ∧ u y 0^2 ≤ D * u y 3 ∧ u y 1^2 ≤ D * u y 2 := by
    obtain ⟨i,j,w⟩ := planar_weight_bound hm hc h k r d hy ht
    change u y 0^2/u y 3 + u y 1^2/u y 2 ≤ D at w
    refine ⟨i.le,j.le,(div_le_iff₀ j).mp ?_, (div_le_iff₀ i).mp ?_⟩
    · exact le_trans (le_add_of_nonneg_right (by positivity)) w
    · exact le_trans (le_add_of_nonneg_left (by positivity)) w
  refine ⟨(g s hs).2.2.1,(g s hs).2.2.2,?_,?_⟩
  · have b := planar_pair_bound hs ht (show 0 ≤ q^2 * D by positivity)
      (fun y hy => (planar_components (d y hy)).2.2.1)
      (fun y hy => (planar_components (d y hy)).2.2.2.2.1)
      (fun y hy => ⟨(g y hy).1,by positivity,by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (g y hy).2.2.2 (sq_nonneg _)⟩)
    exact b
  · have b := planar_pair_bound hs ht (show 0 ≤ q^2 * D by positivity)
      (fun y hy => (planar_components (d y hy)).2.2.2.1)
      (fun y hy => (planar_components (d y hy)).2.2.2.2.2)
      (fun y hy => ⟨(g y hy).2.1,by positivity,by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (g y hy).2.2.1 (sq_nonneg _)⟩)
    exact b

private theorem closed_ball {D H K : ℝ} (a : z 0 ^ 2 ≤ D * z 3) (b : z 1 ^ 2 ≤ D * z 2)
    (h : z 2 ^ 2 + z 4 ^ 2 ≤ H) (k : z 3 ^ 2 + z 5 ^ 2 ≤ K) :
    z ∈ Metric.closedBall 0 (D^2 + H + K + 1) := by
  have h₀ : 0 ≤ H := le_trans (by positivity) h
  have k₀ : 0 ≤ K := le_trans (by positivity) k
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  have r {v : ℝ} (e : v^2 ≤ D^2 + H + K) : ‖v‖ ≤ D^2 + H + K + 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [e,sq_nonneg (v + 1),sq_nonneg (v - 1),sq_nonneg v]
  intro i
  fin_cases i
  · exact r (v := z 0) (by nlinarith [sq_nonneg (D-z 3),sq_nonneg (z 5)])
  · exact r (v := z 1) (by nlinarith [sq_nonneg (D-z 2),sq_nonneg (z 4)])
  · exact r (v := z 2) (by nlinarith [sq_nonneg (z 4)])
  · exact r (v := z 3) (by nlinarith [sq_nonneg (z 5)])
  · exact r (v := z 4) (by nlinarith [sq_nonneg (z 2)])
  · exact r (v := z 5) (by nlinarith [sq_nonneg (z 3)])

/-- Uniform bounds on the inward logarithmic slopes suffice for global existence. -/
theorem planar_global_control {c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : 0 < z 2) (k : 0 < z 3)
    (r : ∀ {u : ℝ → State} {t : ℝ}, u 0 = z →
      (∀ y ∈ Icc (-t) t, HasDerivAt u (planarSystem m q (u y)) y) →
      ∀ {y}, y ∈ Icc (-t) t → 0 < u y 2 ∧ 0 < u y 3 ∧
        (0 ≤ y → -c * u y 2 ≤ u y 4 ∧ -c * u y 3 ≤ u y 5) ∧
        (y ≤ 0 → u y 4 ≤ c * u y 2 ∧ u y 5 ≤ c * u y 3)) :
    ∃ u : ℝ → State, u 0 = z ∧ ContDiff ℝ 2 u ∧
      ∀ y, HasDerivAt u (planarSystem m q (u y)) y := by
  have f := planar_smooth m q 1
  have compact (T : ℝ) (_hT : 0 < T) :
      ∃ K : Set State, IsCompact K ∧ ∀ v : ℝ → State, ∀ t ∈ Icc 0 T, v 0 = z →
        (∀ y ∈ Icc (-t) t, HasDerivAt v (planarSystem m q (v y)) y) →
        v (-t) ∈ K ∧ v t ∈ K := by
    let D := planarWeight z * exp ((2*m+c)*T)
    let E := exp ((1+q^2*D)*T)
    let R := D^2 + (z 2 ^ 2 + z 4 ^ 2) * E + (z 3 ^ 2 + z 5 ^ 2) * E + 1
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    intro v t ht hv d
    have bound (s) (hs : s ∈ Icc (-t) t) : v s ∈ Metric.closedBall 0 R := by
      have x := planar_bounds hm hc (hv.symm ▸ h) (hv.symm ▸ k) (r hv d) d hs ht.2
      rw [hv] at x
      exact closed_ball x.1 x.2.1 x.2.2.1 x.2.2.2
    have w : -t ≤ t := by linarith [ht.1]
    exact ⟨bound _ (left_mem_Icc.mpr w),bound _ (right_mem_Icc.mpr w)⟩
  obtain ⟨v,e,d⟩ := global_of_compact_endpoints f z compact
  have hd : Differentiable ℝ v := fun x => (d x).differentiableAt
  have eq : deriv v = planarSystem m q ∘ v := funext fun x => (d x).deriv
  have h₁ : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨hd, eq.symm ▸ f.continuous.comp hd.continuous⟩
  refine ⟨v,e,?_,d⟩
  exact contDiff_succ_iff_deriv.mpr
    ⟨hd,by simp,eq.symm ▸ f.comp h₁⟩

/-- Every real initial pair of amplitudes with positive h,k and
zero initial field admits a C² solution on the entire real line.
The charge is arbitrary. -/
theorem planar_global (hm : 0 ≤ m) (q : ℝ) (h : 0 < z 2) (k : 0 < z 3)
    (p : z 4 = 0) (l : z 5 = 0) :
    ∃ u : ℝ → State, u 0 = z ∧ ContDiff ℝ 2 u ∧
      ∀ y, HasDerivAt u (planarSystem m q (u y)) y := by
  apply planar_global_control hm (le_refl 0) h k
  intro v t e d y hy
  simpa using planar_outward (e.symm ▸ h) (e.symm ▸ k) (e.symm ▸ p) (e.symm ▸ l) d hy

end Zitter.SelfField
