/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# Integration by parts for a flux with a linear factor

The density is integrable, but multiplying it by a coordinate
can cost the last moment at infinity. Pair the coordinate
with the derivative of the cutoff before passing to the limit.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {F : Fin 3 → Space → ℝ} {g d : Space → ℝ}

/-- No separate moment assumption on the bounding density.
The flux components need not themselves be integrable. -/
theorem weighted_divergence_zero (hf : ∀ k, ContDiff ℝ 1 (F k))
    (hi : Integrable d) (hd : ∀ x, 0 ≤ d x)
    (hb : ∀ k x, ‖F k x‖ ≤ ‖x k‖ * d x)
    (hg : Integrable g) (div : ∀ x, ∑ k, pd (F k) k x = g x) :
    (∫ x, g x) = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  let a := fun n : ℕ => (n + 1 : ℝ)⁻¹
  have ha (n) : 0 < a n := by unfold a; positivity
  have az : Tendsto a atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let f := fun n (x : Space) => χ (a n • x)
  have cf (n) : ContDiff ℝ 1 (f n) :=
    χ.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => a n • x))
  have lhs : Tendsto (fun n => ∫ x, f n x * g x) atTop (𝓝 (∫ x, g x)) :=
    (bump_limit χ hg).comp az
  have grad (n : ℕ) (k : Fin 3) (x : Space) :
      pd (f n) k x = a n * pd χ k (a n • x) := by
    simpa only [sub_zero] using scaled_pd χ.contDiff (a n) 0 x k
  have piece (k : Fin 3) :
      Tendsto (fun n => ∫ x, pd (f n) k x * F k x) atTop (𝓝 0) := by
    have hc : HasCompactSupport (fun x : Space => x k * pd χ k x) :=
      (hasCompactSupport_pd χ.hasCompactSupport k).mul_left
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous
      ((continuous_apply k).mul (continuous_pd χ.contDiff k))
    rw [← integral_zero (α := Space) (G := ℝ) (μ := volume)]
    apply tendsto_integral_of_dominated_convergence
      (F := fun n x => pd (f n) k x * F k x) (fun x => C * d x)
    · exact fun n => ((continuous_pd (cf n) k).mul (hf k).continuous).aestronglyMeasurable
    · exact hi.const_mul _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hb k x) (norm_nonneg _)).trans ?_
      rw [← mul_assoc, grad, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (hd x)
      simpa only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_right_comm] using hC (a n • x)
    · filter_upwards with x
      have hx : Tendsto (fun n => a n • x) atTop (𝓝 0) := by simpa using az.smul_const x
      have h := (az.mul ((continuous_pd χ.contDiff k).continuousAt.tendsto.comp hx)).mul_const
        (F k x)
      simpa only [grad,Function.comp_def,zero_mul] using h
  have h := (tendsto_finsetSum Finset.univ (fun k _ => piece k)).neg
  simp only [Finset.sum_const_zero,neg_zero] at h
  apply tendsto_nhds_unique lhs
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (test_divergence hf (cf n) (χ.hasCompactSupport.comp_smul (ha n).ne') div).symm

end Zitter.SelfField
