/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCubic

/-!
# From a radial probability lower bound to the mean missing charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {C A a : ℝ} {P Q : ℝ → ℝ}

theorem singleLoss_joint (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (l : Localized P Q) :
    Integrable (Function.uncurry (singleLoss P Q)) (μ.prod (volume.restrict (Ioi 0))) := by
  have v := l.norm.integrable.comp_snd μ
  have m : Measurable (fun x : ℝ≥0 × ℝ => 1 - x.2 / max x.2 (x.1 : ℝ)) := by fun_prop
  apply v.mono' (m.aestronglyMeasurable.mul v.aestronglyMeasurable)
  have t : ∀ᵐ x : ℝ≥0 × ℝ ∂μ.prod (volume.restrict (Ioi 0)), 0 < x.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun x : ℝ≥0 × ℝ => 0 < x.2)
      (measurableSet_lt measurable_const measurable_snd)).mpr
    exact Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [t] with x hx
  have b := singleLoss_bounds P Q x.1 hx
  exact (Real.norm_of_nonneg b.1).trans_le b.2

theorem singleLoss_int (l : Localized P Q) (R : ℝ≥0) :
    IntegrableOn (singleLoss P Q R) (Ioi 0) := by
  have m : Measurable (fun r : ℝ => 1 - r / max r (R : ℝ)) := by fun_prop
  apply l.norm.integrable.mono' (m.aestronglyMeasurable.mul l.norm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have b := singleLoss_bounds P Q R hr
  exact (Real.norm_of_nonneg b.1).trans_le b.2

theorem averagedLoss_floor (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (l : Localized P Q)
    (ha : 0 ≤ a) (hs : 0 ≤ A) (hc : 0 ≤ C)
    (lower : ∀ r, 0 < r → C * (r ^ 2 * (1 - A * r)) ≤ density P Q r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ) :
    C * ((3 / 2 * a * (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) - a ^ 3 / 2 * μ.real univ -
      9 / 10 * A * a * (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ)) / 12) ≤
    ∫ r in Ioi (0 : ℝ), missing (μ.real univ) (shells μ) r * density P Q r := by
  have t := singleLoss_joint μ l
  have v := i.const_mul (3 / 2 * a)
  have w := j.const_mul (9 / 10 * A * a)
  have e : Integrable (fun R : ℝ≥0 => 3 / 2 * a * (R : ℝ) ^ 2 - a ^ 3 / 2) μ :=
    v.sub (integrable_const _)
  have k : Integrable (fun R : ℝ≥0 => 3 / 2 * a * (R : ℝ) ^ 2 -
      a ^ 3 / 2 - 9 / 10 * A * a * (R : ℝ) ^ 3) μ := e.sub w
  have out : (∫ R : ℝ≥0, C * ((3 / 2 * a * (R : ℝ) ^ 2 - a ^ 3 / 2 -
      9 / 10 * A * a * (R : ℝ) ^ 3) / 12) ∂μ) ≤
      ∫ R, ∫ r in Ioi (0 : ℝ), singleLoss P Q R r ∂volume ∂μ :=
    integral_mono ((k.div_const 12).const_mul C) t.integral_prod_left
      (fun R => singleLoss_floor ha hs hc lower R (singleLoss_int l R))
  rw [integral_const_mul, integral_div, integral_sub e w, integral_sub v (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mul_comm (μ.real univ),
    integral_integral_swap (f := singleLoss P Q) t] at out
  refine out.trans_eq (setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_))
  have u : Integrable (fun R : ℝ≥0 => r / max r (R : ℝ)) μ := by
    simpa only [div_eq_mul_inv] using (shell_int μ hr).const_mul r
  unfold singleLoss
  rw [integral_mul_const, integral_sub (integrable_const _) u, integral_const, smul_eq_mul,
    mul_one, missing, shell_charge]

end Zitter.BoundElectron
