/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A monotone observable of a finite stationary flow

If d never increases along an integrable divergence-free current,
it stays constant along that current. Compress the range by arctan
so no integrability of d or its derivatives is required.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f d S : Space → ℝ} {V J : Fin 3 → Space → ℝ} {x : Space} {c : ℝ}

private theorem pd_atan (hd : ContDiff ℝ 1 d) (i : Fin 3) (y : Space) :
    pd (fun z => -arctan (d z)) i y = -(1 / (1 + d y ^ 2)) * pd d i y := by
  have e := (hasDerivAt_arctan (d y)).neg.comp_hasFDerivAt y
    (hd.differentiable one_ne_zero y).hasFDerivAt
  unfold pd
  erw [e.fderiv]
  simp

/-- A derivative of one sign along a finite conserved flow vanishes.
This remains true when the transported observable is unbounded. -/
theorem flow_no_decrease (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hi : ∀ i, Integrable (J i))
    (div : ∀ y, ∑ i, pd (J i) i y = 0) (hd : ContDiff ℝ 1 d)
    (dec : ∀ y, ∑ i, J i y * pd d i y ≤ 0) (x : Space) :
    ∑ i, J i x * pd d i x = 0 := by
  let f (y : Space) := -arctan (d y)
  have hf : ContDiff ℝ 1 f := hd.arctan.neg
  have int (k) : Integrable (fun y => f y * J k y) := by
    refine ((hi k).norm.const_mul (π / 2)).mono'
      (hf.continuous.mul (hJ k).continuous).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul,show f y = -arctan (d y) from rfl,norm_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (norm_nonneg _)
  let G (y : Space) := -(1 / (1 + d y ^ 2)) * ∑ i, J i y * pd d i y
  have e (y : Space) : ∑ i, pd (fun z => f z * J i z) i y = G y := by
    simp only [pd_product (hf.differentiable one_ne_zero) ((hJ _).differentiable one_ne_zero),
      Finset.sum_add_distrib,← Finset.mul_sum,div,mul_zero,zero_add]
    unfold G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [pd_atan hd]
    ring
  have ge (y) : 0 ≤ G y :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (dec y)
  have z := nonnegative_divergence_zero (fun k => hf.mul (hJ k)) int e ge x
  exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr (by positivity))

end Zitter.SelfField
