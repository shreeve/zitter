/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialSheetODE

/-!
# Global electrostatic sheets

The square of the density together with the two electrostatic
coordinates gives a coercive quantity of at most exponential growth.
This works at either sign of the potential and for arbitrary data.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 4 → ℝ
variable {m q s : ℝ} {z : State} {u : ℝ → State}

private def size (z : State) : ℝ := (z 0 ^ 2 + z 1 ^ 2) ^ 2 + z 2 ^ 2 + z 3 ^ 2

private def changeRate (m q : ℝ) (z : State) : ℝ :=
  2 * (z 0 ^ 2 + z 1 ^ 2) * (4 * m * z 0 * z 1) + 2 * z 2 * z 3 +
    2 * z 3 * (q ^ 2 * (z 0 ^ 2 + z 1 ^ 2))

private theorem size_deriv (d : HasDerivAt u (axialSheetFlow m q (u s)) s) :
    HasDerivAt (fun y => size (u y)) (changeRate m q (u s)) s := by
  obtain ⟨_, _, a, b⟩ := axial_flow_parts d
  convert (((axial_density_deriv d).fun_pow 2).fun_add (a.fun_pow 2)).fun_add
    (b.fun_pow 2) using 1
  · rfl
  unfold changeRate
  ring

private theorem size_bound (hm : 0 ≤ m) (q : ℝ) (z : State) :
    |changeRate m q z| ≤ (4 * m + 1 + q ^ 2) * size z := by
  let r := z 0 ^ 2 + z 1 ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have w : r ^ 2 + z 2 ^ 2 + z 3 ^ 2 = size z := rfl
  have u : r ^ 2 ≤ size z := by rw [← w]; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  have v : z 2 ^ 2 + z 3 ^ 2 ≤ size z := by rw [← w]; linarith only [sq_nonneg r]
  have j : z 3 ^ 2 + r ^ 2 ≤ size z := by rw [← w]; linarith only [sq_nonneg (z 2)]
  have a := abs_le'.mp (axial_density_rate hm (z 0) (z 1))
  have b : 4 * m * z 0 * z 1 ≤ 2 * m * r := a.1
  have c : -(4 * m * z 0 * z 1) ≤ 2 * m * r := a.2
  change |2 * r * (4 * m * z 0 * z 1) + 2 * z 2 * z 3 +
    2 * z 3 * (q ^ 2 * r)| ≤ _
  rw [abs_le']
  have p := mul_le_mul_of_nonneg_left u hm
  have k := mul_le_mul_of_nonneg_left j (sq_nonneg q)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b hr, p, v, k,
      sq_nonneg (z 2 - z 3), mul_nonneg (sq_nonneg q) (sq_nonneg (z 3 - r))]
  linarith only [mul_le_mul_of_nonneg_left c hr, p, v, k,
    sq_nonneg (z 2 + z 3), mul_nonneg (sq_nonneg q) (sq_nonneg (z 3 + r))]

private theorem size_ball {R : ℝ} (h : size z ≤ R) :
    z ∈ Metric.closedBall 0 (R + 2) := by
  unfold size at h
  have a : 0 ≤ R := le_trans (by positivity) h
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  have k {v : ℝ} (e : v ^ 2 ≤ R + 1) : ‖v‖ ≤ R + 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [e, sq_nonneg (v + 1), sq_nonneg (v - 1), sq_nonneg v]
  have j : z 0 ^ 2 + z 1 ^ 2 ≤ R + 1 := by
    nlinarith only [h, sq_nonneg (z 0 ^ 2 + z 1 ^ 2 - 1), sq_nonneg (z 2), sq_nonneg (z 3),
      sq_nonneg (z 0 ^ 2 + z 1 ^ 2)]
  intro i
  fin_cases i
  · exact k (v := z 0) (by linarith [sq_nonneg (z 1)])
  · exact k (v := z 1) (by linarith [sq_nonneg (z 0)])
  · exact k (v := z 2) (by linarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2), sq_nonneg (z 3)])
  · exact k (v := z 3) (by linarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2), sq_nonneg (z 2)])

/-- Global C² solutions of the axial sheet system for arbitrary data.
Neither a cutoff nor a decay condition enters. -/
theorem axial_sheet_global (hm : 0 ≤ m) (q : ℝ) (z : State) :
    ∃ u : ℝ → State, u 0 = z ∧ ContDiff ℝ 2 u ∧
      ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y := by
  have f := axial_flow_smooth m q
  have compact (T : ℝ) (_hT : 0 < T) :
      ∃ K : Set State, IsCompact K ∧ ∀ v : ℝ → State, ∀ t ∈ Icc 0 T, v 0 = z →
        (∀ y ∈ Icc (-t) t, HasDerivAt v (axialSheetFlow m q (v y)) y) →
        v (-t) ∈ K ∧ v t ∈ K := by
    let R := size z * exp ((4 * m + 1 + q ^ 2) * T)
    refine ⟨Metric.closedBall 0 (R + 2), isCompact_closedBall _ _, ?_⟩
    intro v t ht hv d
    have bound (s) (hs : s ∈ Icc (-t) t) : v s ∈ Metric.closedBall 0 (R + 2) := by
      apply size_ball
      unfold R
      rw [← hv]
      apply planar_exp_bound (f := fun x => size (v x)) (g := fun x => changeRate m q (v x))
        hs ht.2 (by positivity) (by unfold size; positivity) (fun y hy => size_deriv (d y hy))
      intro y _
      have e := abs_le'.mp (size_bound hm q (v y))
      exact ⟨fun _ => e.1, fun _ => e.2⟩
    have w : -t ≤ t := by linarith [ht.1]
    exact ⟨bound _ (left_mem_Icc.mpr w), bound _ (right_mem_Icc.mpr w)⟩
  obtain ⟨v, e, d⟩ := global_of_compact_endpoints f z compact
  have hd : Differentiable ℝ v := fun x => (d x).differentiableAt
  have eq : deriv v = axialSheetFlow m q ∘ v := funext fun x => (d x).deriv
  have h₁ : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨hd, eq.symm ▸ f.continuous.comp hd.continuous⟩
  refine ⟨v, e, ?_, d⟩
  exact contDiff_succ_iff_deriv.mpr ⟨hd, by simp, eq.symm ▸ f.comp h₁⟩

end Zitter.SelfField
