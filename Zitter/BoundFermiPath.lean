/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiLimit

/-!
# Continuous paths of scaled Fermi sources
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem shape_integral {F : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ t, Measurable (F t))
    (b : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖F t x‖ ≤ C)
    (c : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 1)) :
    ContinuousOn (fun t => ∫ x in Ioi (0 : ℝ), shapeRadial t x * F t x) (Icc 0 1) := by
  intro t ht
  let u := fun x : ℝ => exp 1 * (x ^ 2 * exp (-1 * x)) * C
  have i : IntegrableOn u (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_two, u, IntegrableOn] using
      (((power_int (s := 2) (by norm_num) one_pos).integrable.const_mul (exp 1)).mul_const C)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => shapeRadial t x * F t x)
    (f := fun x => shapeRadial t x * F t x) (l := 𝓝[Icc 0 1] t) u ?_ ?_ i ?_
  · exact Eventually.of_forall fun t => ((shape_measurable t).mul (h t)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul (shape_majorant ht x) (b t ht x) (norm_nonneg _) (by positivity)
  have n : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae n] with x hx
  exact ((shape_cut hx t ht).tendsto).mul ((c x t ht).tendsto)

theorem shape_path {R : ℝ → ℝ} (hz : 0 < z) (c : ContinuousOn R (Icc 0 1))
    (p : ∀ t ∈ Icc (0 : ℝ) 1, 0 < R t) (hr : 0 < r) :
    ContinuousOn (fun t => shells (dilate (fermiShape z t) (R t)) r) (Icc 0 1) := by
  have a : ContinuousOn (fun t => ∫ x in Ioi (0 : ℝ), shapeRadial t x) (Icc 0 1) := by
    simpa only [mul_one] using shape_integral (F := fun _ _ => 1) (C := 1)
      (fun _ => measurable_const) (by intros; simp) (fun _ => continuousOn_const)
  have d : ContinuousOn
      (fun t => ∫ x in Ioi (0 : ℝ), shapeRadial t x / max r (R t * x)) (Icc 0 1) := by
    simp_rw [div_eq_mul_inv]
    refine shape_integral (F := fun t x => (max r (R t * x))⁻¹) (C := r⁻¹)
      (fun _ => by fun_prop) (fun t _ x => ?_) (fun x => ?_)
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hr.le.trans (le_max_left _ _)))]
      exact inv_anti₀ hr (le_max_left _ _)
    exact ((continuousOn_const (c := r)).sup (c.mul_const x)).inv₀
      (fun _ _ => (hr.trans_le (le_max_left _ _)).ne')
  exact (d.neg.div (a.div_const z) (fun _ ht => (div_pos (shape_norm_pos ht.1) hz).ne')).congr
    (fun _ ht => shape_field hz ht.1 (p _ ht) hr)

end Zitter.BoundElectron
