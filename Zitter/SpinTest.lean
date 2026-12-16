/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian
import Zitter.SpinWindow

/-!
# A scalar test against a three-dimensional spin current

Assume div F = c P and |Fᵢ|, |P| ≤ ρ. A one-dimensional test
w of u = c(xⱼ − d) controls a weighted integral of Fⱼ using
only the density. This also applies to integrated currents.
No equation for the electromagnetic field enters.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {F : Fin 3 → Space → ℝ} {P ρ : Space → ℝ} {c d a : ℝ}

theorem pd_coordinate_weight {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (c d : ℝ) (i j : Fin 3) (x : Space) :
    pd (fun y => w (c * (y j - d))) i x =
      if i = j then c * deriv w (c * (x j - d)) else 0 := by
  have h := ((hasFDerivAt_apply j x (𝕜 := ℝ)).sub_const d).const_mul c
  have k := ((hw.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt x h
  unfold pd
  erw [k.fderiv]
  by_cases e : i = j
  · simp [e, mul_comm]
  simp [e, Ne.symm e]

/-- A certificate for weighted axial spin. The integrable cost
controls both the test flux and the residual after integration
by parts. The target weight r can be discontinuous. -/
theorem spin_test (hf : ∀ i, ContDiff ℝ 1 (F i)) (hp : Continuous P)
    (bf : ∀ i x, |F i x| ≤ ρ x) (bp : ∀ x, |P x| ≤ ρ x)
    (hc : c ≠ 0) (div : ∀ x, ∑ i, pd (F i) i x = c * P x)
    (j : Fin 3) (d : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {r g : Space → ℝ} (hr : Measurable r) (ir : Integrable (fun x => r x * F j x))
    (ig : Integrable (fun x => g x * ρ x))
    (cost : ∀ x, |r x - deriv w (c * (x j - d))| + |w (c * (x j - d))| ≤ g x) :
    |∫ x, r x * F j x| ≤ ∫ x, g x * ρ x := by
  let u (x : Space) := c * (x j - d)
  let v (x : Space) := w (u x)
  have cu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have cv : ContDiff ℝ 1 v := hw.comp cu
  have n (x) : 0 ≤ ρ x := (abs_nonneg _).trans (bp x)
  have kv (x) : |v x| ≤ g x := (le_add_of_nonneg_left (abs_nonneg _)).trans (cost x)
  have flux (i) : Integrable (fun x => v x * F i x) := by
    apply ig.mono' (cv.continuous.mul (hf i).continuous).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (kv x) (bf i x) (abs_nonneg _) ((abs_nonneg _).trans (kv x))
  let R (x : Space) := (r x - deriv w (u x)) * F j x - v x * P x
  have b (x) : ‖R x‖ ≤ g x * ρ x := by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (bf j x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (bp x) (abs_nonneg _))).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (cost x) (n x))
  have cd := (contDiff_one_iff_deriv.mp hw).2.comp cu.continuous
  have iR : Integrable R := ig.mono'
    (((hr.sub cd.measurable).mul (hf j).continuous.measurable).sub
      (cv.continuous.mul hp).measurable).aestronglyMeasurable (Eventually.of_forall b)
  have h : (∫ x, c * (r x * F j x - R x)) = 0 := by
    apply spatial_divergence_zero (fun i => cv.mul (hf i)) flux ((ir.sub iR).const_mul c)
    intro x
    have e (i) : pd v i x = if i = j then c * deriv w (u x) else 0 :=
      pd_coordinate_weight hw c d i j x
    simp only [pd_product (cv.differentiable one_ne_zero) ((hf _).differentiable one_ne_zero),
      Finset.sum_add_distrib, ← Finset.mul_sum, div, e, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.sub_apply, R]
    ring
  rw [integral_const_mul, integral_sub ir iR] at h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)]
  exact norm_integral_le_of_norm_le ig (Eventually.of_forall b)

end Zitter.SelfField
