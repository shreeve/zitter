/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenWronskian

/-!
# Averaging the scaled determinant without a smoothness assumption on H

Use measurability of the derivative of the determinant on the open
interval. This permits dominated convergence with discontinuous
screening slope, including a kink at the normalization point.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

private theorem limit_integral (A : ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, A * (1 - x) ^ 9) = A / 10 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y => -(A / 10) * (1 - y) ^ 10) (A * (1 - x) ^ 9) x := by
    refine ((((hasDerivAt_id' x).const_sub 1).fun_pow 10).const_mul (-(A / 10))).congr_deriv ?_
    norm_num
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => A * (1 - x) ^ 9)).intervalIntegrable _ _)]
  norm_num

/-- Average the derivatives on a fixed unit interval. Only continuity
at endpoints and the interior derivative data are required. -/
theorem ninth_average {u : ℕ → ℝ → ℝ} {A K : ℝ} (hc : ∀ i, ContinuousOn (u i) (Icc 0 1))
    (hd : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (u i) x)
    (hb : ∀ i, ∀ x ∈ Ioo (0 : ℝ) 1, |deriv (u i) x| ≤ K)
    (hl : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun i => deriv (u i) x) atTop (𝓝 (A * (1 - x) ^ 9))) :
    Tendsto (fun i => u i 1 - u i 0) atTop (𝓝 (A / 10)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hs : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hm (i : ℕ) : AEStronglyMeasurable (deriv (u i)) μ :=
    (measurable_deriv _).aestronglyMeasurable
  have hk : Integrable (fun _ => K) μ :=
    integrableOn_const (measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)).ne
  have he (i : ℕ) : ∀ᵐ x ∂μ, ‖deriv (u i) x‖ ≤ K := by
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact hb i x hx
  have hi (i : ℕ) : IntervalIntegrable (deriv (u i)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hk.mono' (hm i) (he i)
  rw [← limit_integral A]
  have h := tendsto_integral_of_dominated_convergence (F := fun i => deriv (u i))
    (f := fun x => A * (1 - x) ^ 9) (fun _ => K) hm hk he (hs.mono hl)
  refine h.congr' (Eventually.of_forall fun i => ?_)
  unfold μ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hc i) (fun x hx => (hd i x hx).hasDerivAt) (hi i)

end ScreenBranch

end Zitter.MassScale
